import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1573_aux

namespace Block1573
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
local instance : DecidableEq GateOp := gateOpDecEq

abbrev V (C : Circuit) (x : List Bool) (u : Nat) := (C.wires x).getD u false

def step (w : List Bool) (g : Gate) := w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem pre (gs : List Gate) (w : List Bool) : w <+: gs.foldl step w := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih => exact (List.prefix_append w _).trans (ih (step w g))

theorem len (gs : List Gate) (w : List Bool) : (gs.foldl step w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih => simp [List.foldl_cons, ih, step]; omega

theorem getpre {p q : List Bool} (h : p <+: q) (i : Nat) (hi : i < p.length) : q.getD i false = p.getD i false := by
  obtain ⟨r, rfl⟩ := h
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem inp (C : Circuit) (x : List Bool) (i : Nat) (hi : i < x.length) : V C x i = x.getD i false := getpre (pre C.gates x) i hi

theorem at_eq {C : Circuit} {j : Nat} (hj : j < C.size) : gateAt C j = C.gates[j]'hj := by change j < C.gates.length at hj; simp [gateAt, List.getD_eq_getElem?_getD, hj]

theorem eval (C : Circuit) (x : List Bool) {N j : Nat} (hx : x.length = N) (hj : j < C.size) (hb : ReadsBack N C) :
    V C x (N+j) = (gateAt C j).op.eval ((gateAt C j).inputs.map (V C x)) := by
  change j < C.gates.length at hj
  let p := (C.gates.take j).foldl step x
  have hp : p.length = N + j := by simp [p, len, hx, Nat.min_eq_left (le_of_lt hj)]
  have he : C.wires x = (C.gates.drop (j+1)).foldl step (step p (gateAt C j)) := by
    unfold Circuit.wires
    change C.gates.foldl step x = _
    conv_lhs => rw [show C.gates = C.gates.take j ++ C.gates[j] :: C.gates.drop (j+1) by simp]
    rw [List.foldl_append, List.foldl_cons, at_eq hj]
  have hs : step p (gateAt C j) <+: C.wires x := he ▸ pre _ _
  have hsp : p <+: C.wires x := (List.prefix_append p _).trans hs
  have hget : V C x (N+j) = (gateAt C j).op.eval ((gateAt C j).inputs.map fun i => p.getD i false) := by
    unfold V
    rw [getpre hs _ (by simp [step, hp])]
    simp [step, ← hp]
  rw [hget]
  congr 1
  exact List.map_congr_left fun i hi => (getpre hsp i (hp ▸ hb j hj i hi)).symm

def splitOp : Bool → GateOp | true => .and | false => .or

theorem localCert (op : GateOp) (l : List Nat) (v : Nat → Bool) (t : Bool)
    (hop : op = .and ∨ op = .or) (hlen : l.length ≤ 2) :
    ∃ k : Finset Nat, (∀ i ∈ k, i ∈ l) ∧ k.card ≤ (if op = splitOp t then 2 else 1) ∧
      (op = splitOp t → k = l.toFinset) ∧
      (op.eval (l.map v) = t → (∀ i ∈ k, v i = t) ∧
        ∀ u : Nat → Bool, (∀ i ∈ k, u i = t) → op.eval (l.map u) = t) := by
  classical
  by_cases h : op = splitOp t
  · refine ⟨l.toFinset, by simp, by simpa [h] using l.toFinset_card_le.trans hlen, by simp, ?_⟩
    subst op
    cases t <;> simp [splitOp, GateOp.eval, List.all_eq_true, List.any_eq_false]
  · by_cases e : op.eval (l.map v) = t
    · have ex : ∃ i ∈ l, v i = t := by
        rcases hop with rfl | rfl <;> cases t <;> simp_all [splitOp, GateOp.eval, List.all_eq_false, List.any_eq_true]
      obtain ⟨i, hi, hiv⟩ := ex
      refine ⟨{i}, by simpa using hi, by simp [h], by simp [h], fun _ => ⟨by simpa using hiv, ?_⟩⟩
      intro u hu
      have hut := hu i (Finset.mem_singleton_self _)
      rcases hop with rfl | rfl <;> cases t <;> simp_all [splitOp, GateOp.eval, List.all_eq_false, List.any_eq_true] <;> exact ⟨i, hi, hut⟩
    · exact ⟨∅, by simp, by simp, by simp [h], by simp [e]⟩

abbrev Edge (N : Nat) (K : Nat → Finset Nat) (u v : Nat) := ∃ j, v = N+j ∧ u ∈ K j
abbrev Tr (N : Nat) (K : Nat → Finset Nat) := Relation.ReflTransGen (Edge N K)

noncomputable def leaves (N root : Nat) (K : Nat → Finset Nat) : Finset Nat := by
  classical exact (Finset.range N).filter fun i => Tr N K i root
noncomputable def nodes (N sz root : Nat) (K : Nat → Finset Nat) : Finset Nat := by
  classical exact (Finset.range sz).filter fun j => Tr N K (N+j) root

theorem countCert (N sz root : Nat) (K : Nat → Finset Nat) (branch : Nat → Prop) [DecidablePred branch]
    (hr : root < N+sz) (hk : ∀ j < sz, ∀ i ∈ K j, i < N+j)
    (hcap : ∀ j < sz, (K j).card ≤ (if branch j then 2 else 1)) :
    (leaves N root K).card ≤ ((nodes N sz root K).filter branch).card + 1 := by
  classical
  let G := nodes N sz root K
  let L := leaves N root K
  let U := L ∪ G.image (N+·)
  have hcard : U.card = L.card + G.card := by
    have hd : Disjoint L (G.image (N+·)) := by
      simp only [Finset.disjoint_left, L, leaves, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      rintro _ ⟨hi, _⟩ ⟨j, _, rfl⟩; omega
    rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ (fun a b hab => by omega)]
  have dec : ∀ {a b}, Tr N K a b → b < N+sz → a ≤ b := by
    intro a b path
    induction path with
    | refl => simp
    | tail _ e ih => rcases e with ⟨j, rfl, hj⟩; intro hb; have h := hk j (by omega) _ hj; have := ih (by omega); omega
  have cover : U ⊆ insert root (G.biUnion K) := by
    intro i hi
    have reach : Tr N K i root := by
      rcases Finset.mem_union.1 hi with hi | hi
      · exact (Finset.mem_filter.1 hi).2
      · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.1 hi; exact (Finset.mem_filter.1 hj).2
    rcases Relation.ReflTransGen.cases_head reach with rfl | ⟨v, ⟨j, rfl, hmem⟩, path⟩
    · simp
    · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by have := dec path hr; omega), path⟩, hmem⟩)
  have cap : ∑ j ∈ G, (K j).card ≤ ∑ j ∈ G, (1 + if branch j then 1 else 0) := by
    refine Finset.sum_le_sum fun j hj => ?_
    have h := hcap j (Finset.mem_range.1 (Finset.mem_filter.1 hj).1)
    split_ifs at * <;> omega
  have h1 := Finset.card_le_card cover
  have h2 := Finset.card_insert_le root (G.biUnion K)
  have h3 : (G.biUnion K).card ≤ _ := Finset.card_biUnion_le
  rw [Finset.sum_add_distrib] at cap
  simp only [Finset.sum_const, Nat.nsmul_eq_mul, mul_one, Finset.sum_boole] at cap
  change (∑ j ∈ G, (K j).card) ≤ G.card + (G.filter branch).card at cap
  change L.card ≤ (G.filter branch).card + 1
  omega

structure Certificate (N : Nat) (C : Circuit) (x : List Bool) (t : Bool) where
  kids : Nat → Finset Nat
  actual : ∀ j < C.size, ∀ i ∈ kids j, i ∈ (gateAt C j).inputs
  cap : ∀ j < C.size, (kids j).card ≤ (if (gateAt C j).op = splitOp t then 2 else 1)
  full : ∀ j < C.size, (gateAt C j).op = splitOp t → kids j = (gateAt C j).inputs.toFinset
  good : ∀ j < C.size, V C x (N+j) = t → (∀ i ∈ kids j, V C x i = t) ∧
    ∀ y : List Bool, y.length = N → (∀ i ∈ kids j, V C y i = t) → V C y (N+j) = t

noncomputable def certificate {N : Nat} {C : Circuit} {x : List Bool} (t : Bool)
    (hm : Monotone2 C) (hb : ReadsBack N C) (hx : x.length = N) : Certificate N C x t := by
  classical
  have h (j : Nat) (hj : j < C.size) := localCert (gateAt C j).op (gateAt C j).inputs (V C x) t
    (by have := hm _ (List.getElem_mem (l := C.gates) hj); rw [at_eq hj]; exact this.1)
    (by rw [at_eq hj]; exact (hm _ (List.getElem_mem hj)).2)
  let k j := if hj : j < C.size then (h j hj).choose else ∅
  have spec j (hj : j < C.size) : k j = (h j hj).choose := dite_eq_left hj
  refine ⟨k, fun j hj => (spec j hj) ▸ (h j hj).choose_spec.1,
    fun j hj => (spec j hj) ▸ (h j hj).choose_spec.2.1,
    fun j hj => (spec j hj) ▸ (h j hj).choose_spec.2.2.1, ?_⟩
  intro j hj val
  rw [spec j hj]
  obtain ⟨h1,h2⟩ := (h j hj).choose_spec.2.2.2 ((eval C x hx hj hb) ▸ val)
  exact ⟨h1, fun y hy h' => (eval C y hy hj hb).trans (h2 _ h')⟩

theorem Certificate.changed {N root : Nat} {C : Circuit} {x y : List Bool} {t : Bool}
    (cert : Certificate N C x t) (hb : ReadsBack N C) (hx : x.length = N) (hy : y.length = N)
    (hr : root < N+C.size) (h0 : V C x root = t) (h1 : V C y root ≠ t) :
    ∃ a ∈ leaves N root cert.kids, x.getD a false ≠ y.getD a false := by
  classical
  induction root using Nat.strong_induction_on with
  | ind root ih =>
    by_cases h : root < N
    · refine ⟨root, Finset.mem_filter.2 ⟨Finset.mem_range.2 h, .refl⟩, ?_⟩
      rw [inp _ _ _ (hx ▸ h)] at h0; rw [inp _ _ _ (hy ▸ h)] at h1; aesop
    · let j := root-N
      have he : root = N+j := by dsimp [j]; omega
      have hj : j < C.size := by omega
      obtain ⟨good, lift⟩ := cert.good j hj (he ▸ h0)
      have ex : ∃ i ∈ cert.kids j, V C y i ≠ t := by
        by_contra! z
        exact h1 (he ▸ lift y hy z)
      obtain ⟨i,hi,hn⟩ := ex
      have hlt := hb j hj i (cert.actual j hj i hi)
      obtain ⟨a,ha,hd⟩ := ih i (by omega) (by omega) (good i hi) hn
      obtain ⟨har, hat⟩ := Finset.mem_filter.1 ha
      exact ⟨a, Finset.mem_filter.2 ⟨har, hat.tail ⟨j,he,hi⟩⟩, hd⟩

noncomputable def raw {n : Nat} (x : Fin n → Bool) := List.ofFn x ++ [false,true]
@[simp] theorem raw_len {n : Nat} (x : Fin n → Bool) : (raw x).length = n+2 := by simp [raw]
@[simp] theorem raw_in {n : Nat} (x : Fin n → Bool) (i : Fin n) : (raw x).getD i false = x i := by
  simp [raw, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp : i.val < (List.ofFn x).length)]

theorem diff_var {n : Nat} {x y : Fin n → Bool} {a : Nat} (h : (raw x).getD a false ≠ (raw y).getD a false) :
    ∃ i : Fin n, a = i.val ∧ x i ≠ y i := by
  by_cases ha : a < n
  · exact ⟨⟨a,ha⟩,rfl, by simpa only [← raw_in] using h⟩
  · simp [raw, List.getD_eq_getElem?_getD, List.getElem?_append_right (show (List.ofFn x).length ≤ a by simpa using Nat.le_of_not_gt ha), List.getElem?_append_right (show (List.ofFn y).length ≤ a by simpa using Nat.le_of_not_gt ha)] at h

noncomputable def block {n m : Nat} (owner : Fin n → Fin m) (i : Fin m) (x : Fin n → Bool) : Bool := by
  classical exact decide (∀ j, owner j = i → x j = true)
noncomputable def unionFn {n m : Nat} (owner : Fin n → Fin m) (x : Fin n → Bool) : Bool := by
  classical exact decide (∃ i, block owner i x = true)

abbrev Computes {n m : Nat} (owner : Fin n → Fin m) (C : Circuit) (f g : Nat) :=
  Monotone2 C ∧ ReadsBack (n+2) C ∧ f < n+2+C.size ∧ g < n+2+C.size ∧ ∀ x : Fin n → Bool,
  V C (raw x) f = (List.ofFn x).all id ∧ V C (raw x) g = unionFn owner x

abbrev andG (C : Circuit) := (Finset.range C.size).filter fun j => (gateAt C j).op = .and
abbrev orG (C : Circuit) := (Finset.range C.size).filter fun j => (gateAt C j).op = .or

theorem allLeaves {n m : Nat} {owner : Fin n → Fin m} {C : Circuit} {f g : Nat} (c : Computes owner C f g)
    (cert : Certificate (n+2) C (raw (fun _ : Fin n => true)) true) (j : Fin n) :
    j.val ∈ leaves (n+2) f cert.kids := by
  classical
  let y : Fin n → Bool := fun i => decide (i ≠ j)
  have h0 : V C (raw (fun _ : Fin n => true)) f = true := by rw [(c.2.2.2.2 _).1]; simp
  have h1 : V C (raw y) f ≠ true := by rw [(c.2.2.2.2 _).1]; simp [List.all_eq_true, y]
  obtain ⟨a,ha,hd⟩ := cert.changed c.2.1 (raw_len _) (raw_len _) c.2.2.1 h0 h1
  obtain ⟨i,rfl,hi⟩ := diff_var hd
  have : i = j := by simpa [y] using hi
  simpa [this] using ha

theorem and_bound {n m : Nat} {owner : Fin n → Fin m} {C : Circuit} {f g : Nat} (c : Computes owner C f g) : n ≤ (andG C).card + 1 := by
  classical
  let cert := certificate true c.1 c.2.1 (raw_len (fun _ : Fin n => true))
  have sub : Finset.range n ⊆ leaves (n+2) f cert.kids := fun i hi => allLeaves c cert ⟨i,Finset.mem_range.1 hi⟩
  have h := countCert (n+2) C.size f cert.kids (fun j => (gateAt C j).op = splitOp true) c.2.2.1
    (fun j hj i hi => c.2.1 j hj i (cert.actual j hj i hi)) cert.cap
  have sub2 : (nodes (n+2) C.size f cert.kids).filter (fun j => (gateAt C j).op = splitOp true) ⊆ andG C := by
    intro j hj; obtain ⟨h1,h2⟩ := Finset.mem_filter.1 hj; exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 h1).1,h2⟩
  have h' := Finset.card_le_card sub; rw [Finset.card_range] at h'; have := Finset.card_le_card sub2; omega

theorem or_bound {n m : Nat} {owner : Fin n → Fin m} {C : Circuit} {f g : Nat} (sur : Function.Surjective owner) (c : Computes owner C f g) : m ≤ (orG C).card + 1 := by
  classical
  let cert := certificate false c.1 c.2.1 (raw_len (fun _ : Fin n => false))
  have h0 : V C (raw (fun _ : Fin n => false)) g = false := by
    rw [(c.2.2.2.2 _).2]; simp only [unionFn, block, decide_eq_true_eq, decide_eq_false_iff_not, not_exists, not_forall]
    intro i; obtain ⟨j,hj⟩ := sur i; exact ⟨j,by simp [hj]⟩
  have hit (i : Fin m) : ∃ j : Fin n, j.val ∈ leaves (n+2) g cert.kids ∧ owner j = i := by
    let y : Fin n → Bool := fun j => decide (owner j = i)
    have h1 : V C (raw y) g ≠ false := by rw [(c.2.2.2.2 _).2]; simp only [unionFn, block, decide_eq_true_eq, ne_eq, decide_eq_false_iff_not, not_not]; exact ⟨i, by simp [y]⟩
    obtain ⟨a,ha,hd⟩ := cert.changed c.2.1 (raw_len _) (raw_len _) c.2.2.2.1 h0 h1
    obtain ⟨j,rfl,hj⟩ := diff_var hd
    exact ⟨j,ha,by simpa [y] using hj⟩
  choose j hj hown using hit
  have injective : Function.Injective (fun i => (j i).val) := fun a b hab => by
    have he := congrArg owner (Fin.ext hab : j a = j b); simpa [hown] using he
  have sub : Finset.univ.image (fun i => (j i).val) ⊆ leaves (n+2) g cert.kids := by
    intro a ha; obtain ⟨i,_,rfl⟩ := Finset.mem_image.1 ha; exact hj i
  have hc := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ injective, Finset.card_univ, Fintype.card_fin] at hc
  have h := countCert (n+2) C.size g cert.kids (fun j => (gateAt C j).op = splitOp false) c.2.2.2.1
    (fun j hj i hi => c.2.1 j hj i (cert.actual j hj i hi)) cert.cap
  have sub2 : (nodes (n+2) C.size g cert.kids).filter (fun j => (gateAt C j).op = splitOp false) ⊆ orG C := by
    intro j hj; obtain ⟨h1,h2⟩ := Finset.mem_filter.1 hj; exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 h1).1,h2⟩
  have := Finset.card_le_card sub2; omega

abbrev Valid (n : Nat) (C : Circuit) := Monotone2 C ∧ ReadsBack (n+2) C
structure Ext (n : Nat) (C D : Circuit) : Prop where
  size : C.size ≤ D.size
  old : ∀ x : Fin n → Bool, ∀ i < n+2+C.size, V D (raw x) i = V C (raw x) i

theorem Ext.refl {n C} : Ext n C C := ⟨le_rfl, by simp⟩
theorem Ext.trans {n C D E} (h : Ext n C D) (k : Ext n D E) : Ext n C E :=
  ⟨h.size.trans k.size, fun x i hi => (k.old x i (by have := h.size; omega)).trans (h.old x i hi)⟩

def snoc (C : Circuit) (g : Gate) : Circuit := ⟨C.gates ++ [g], C.output⟩
@[simp] theorem snoc_size (C : Circuit) (g : Gate) : (snoc C g).size = C.size+1 := by simp [snoc,Circuit.size]
theorem snoc_wires (C : Circuit) (g : Gate) (x : List Bool) : (snoc C g).wires x = step (C.wires x) g := by simp [snoc, Circuit.wires, step]

theorem addGate {n : Nat} {C : Circuit} (valid : Valid n C) (t : Bool) (a b : Nat) (ha : a < n+2+C.size) (hb : b < n+2+C.size) :
    ∃ D : Circuit, Valid n D ∧ Ext n C D ∧ D.size = C.size+1 ∧
      ∀ x : Fin n → Bool, V D (raw x) (n+2+C.size) = t ↔ V C (raw x) a = t ∧ V C (raw x) b = t := by
  let gate : Gate := ⟨splitOp t, [a,b]⟩
  let D := snoc C gate
  have hsize : D.size = C.size + 1 := snoc_size ..
  have wlen (x : Fin n → Bool) : (C.wires (raw x)).length = n+2+C.size := (len C.gates (raw x)).trans (by simp [Circuit.size])
  refine ⟨D, ⟨?_,?_⟩, ⟨by omega,?_⟩, hsize, ?_⟩
  · intro q hq
    rcases List.mem_append.1 hq with hq | hq
    · exact valid.1 q hq
    · have he : q = gate := List.mem_singleton.1 hq
      subst q; cases t <;> simp [gate,splitOp]
  · intro j hj i hi
    change j < D.size at hj
    by_cases h : j < C.size
    · have he : gateAt D j = gateAt C j := by rw [at_eq hj, at_eq h]; exact List.getElem_append_left h
      rw [he] at hi; exact valid.2 j h i hi
    · have ej : j = C.size := by omega
      subst j
      have he : gateAt D C.size = gate := by simp [gateAt,D,snoc,Circuit.size, List.getD_eq_getElem?_getD]
      rw [he] at hi
      rcases List.mem_cons.1 hi with rfl | hi; exact ha
      exact (List.mem_singleton.1 hi) ▸ hb
  · intro x i hi
    unfold V
    rw [snoc_wires]
    exact getpre (List.prefix_append _ _) i ((wlen x) ▸ hi)
  · intro x
    unfold V
    rw [snoc_wires, ← wlen x]
    cases t <;> simp [step, gate, splitOp, GateOp.eval]

theorem foldSet {n : Nat} {α : Type} [DecidableEq α] {C : Circuit} (valid : Valid n C) (t : Bool)
    (S : Finset α) (ne : S.Nonempty) (wire : α → Nat) (bounds : ∀ a ∈ S, wire a < n+2+C.size) :
    ∃ D r, Valid n D ∧ Ext n C D ∧ D.size+1 = C.size + S.card ∧ r < n+2+D.size ∧
      ∀ x : Fin n → Bool, V D (raw x) r = t ↔ ∀ a ∈ S, V C (raw x) (wire a) = t := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at ne
  | @insert a S ha ih =>
    by_cases hn : S.Nonempty
    · obtain ⟨D,r,vd,ext,sz,rb,sem⟩ := ih hn (fun b hb => bounds b (Finset.mem_insert_of_mem hb))
      have ab := bounds a (Finset.mem_insert_self ..)
      have eb := ext.size
      obtain ⟨E,ve,ext',sz',sem'⟩ := addGate vd t (wire a) r (by omega) rb
      refine ⟨E,n+2+D.size,ve,ext.trans ext',by rw [Finset.card_insert_of_notMem ha]; omega,by omega,?_⟩
      intro x
      rw [sem',ext.old x (wire a) ab,sem]; simp
    · have hs := Finset.not_nonempty_iff_eq_empty.1 hn
      subst S
      refine ⟨C,wire a,valid,.refl,by simp,bounds _ (by simp),by simp⟩

noncomputable def fiber {n m : Nat} (owner : Fin n → Fin m) (i : Fin m) := Finset.univ.filter (fun j => owner j = i)

theorem products {n m : Nat} (owner : Fin n → Fin m) (sur : Function.Surjective owner) (I : Finset (Fin m)) :
    ∃ C : Circuit, ∃ w : Fin m → Nat, Valid n C ∧ C.size + I.card = ∑ i ∈ I, (fiber owner i).card ∧
      ∀ i ∈ I, w i < n+2+C.size ∧ ∀ x : Fin n → Bool, V C (raw x) (w i) = block owner i x := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨⟨[],0⟩,fun _ => 0,⟨by simp [Monotone2],by simp [ReadsBack]⟩,by simp [Circuit.size],by simp⟩
  | @insert i I hi ih =>
    obtain ⟨C,w,valid,sz,hw⟩ := ih
    obtain ⟨a,hai⟩ := sur i
    have ne : (fiber owner i).Nonempty := ⟨a,by simp [fiber,hai]⟩
    obtain ⟨D,r,vd,ed,sz',rb,sem⟩ := foldSet valid true (fiber owner i) ne Fin.val (fun j _ => by have := j.isLt; omega)
    refine ⟨D,Function.update w i r,vd,by rw [Finset.card_insert_of_notMem hi,Finset.sum_insert hi]; omega,?_⟩
    intro k hk
    rcases Finset.mem_insert.1 hk with rfl | hk
    · rw [Function.update_self]; refine ⟨rb,?_⟩
      intro x; apply Bool.eq_iff_iff.mpr; rw [sem]; simp only [block,decide_eq_true_eq]
      have e (j : Fin n) : V C (raw x) j = x j := (inp _ _ _ (by simp; omega)).trans (raw_in ..)
      simp only [fiber,Finset.mem_filter,Finset.mem_univ,true_and,e]
    · have hki : k ≠ i := fun e => hi (e ▸ hk)
      rw [Function.update_of_ne hki]
      obtain ⟨b,s⟩ := hw k hk
      exact ⟨by have := ed.size; omega,fun x => (ed.old x _ b).trans (s x)⟩

theorem upper {n m : Nat} (owner : Fin n → Fin m) (hm : 2 ≤ m) (sur : Function.Surjective owner) :
    ∃ C f g, Computes owner C f g ∧ C.size = n+m-2 := by
  classical
  obtain ⟨C,w,vc,sz,hw⟩ := products owner sur Finset.univ
  have fs : ∑ i : Fin m, (fiber owner i).card = n := by
    simpa [fiber] using (Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ) (f := owner) (by simp)).symm
  simp only [Finset.card_univ,Fintype.card_fin,fs] at sz
  have ne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0,by omega⟩,by simp⟩
  obtain ⟨D,f,vd,ext,sd,bf,F⟩ := foldSet vc true Finset.univ ne w fun i hi => (hw i hi).1
  obtain ⟨E,g,ve,ext',se,bg,G⟩ := foldSet vd false Finset.univ ne w fun i hi => by have := (hw i hi).1; have := ext.size; omega
  simp only [Finset.card_univ,Fintype.card_fin] at sd se
  refine ⟨E,f,g,⟨ve.1,ve.2,by have := ext'.size; omega,bg,?_⟩,by omega⟩
  intro x
  have hW (i : Fin m) := (hw i (Finset.mem_univ _)).2 x
  constructor
  · rw [ext'.old x f bf]; apply Bool.eq_iff_iff.mpr; rw [F]
    simp only [Finset.mem_univ,forall_const,hW,block,decide_eq_true_eq,List.all_eq_true,List.mem_ofFn,id_eq,forall_exists_index,forall_apply_eq_imp_iff]
    constructor
    · intro h j; exact h (owner j) j rfl
    · intro h _ j _; exact h j
  · have b (i : Fin m) : V D (raw x) (w i) = block owner i x := (ext.old x _ (hw i (Finset.mem_univ _)).1).trans (hW i)
    have H := G x
    simp only [Finset.mem_univ,forall_const,b] at H
    have Hu : unionFn owner x = false ↔ ∀ i, block owner i x = false := by simp [unionFn]
    have eqB (a b : Bool) (ab : a = false ↔ b = false) : a = b := by cases a <;> cases b <;> simp_all
    exact eqB _ _ (H.trans Hu.symm)

theorem gate_partition (C : Circuit) (hm : Monotone2 C) : (andG C).card + (orG C).card = C.size := by
  classical
  have hdis : Disjoint (andG C) (orG C) := by
    refine Finset.disjoint_left.2 fun j h1 h2 => ?_
    have e := (Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2
    contradiction
  have hu : andG C ∪ orG C = Finset.range C.size := by
    ext j
    constructor
    · intro h
      rcases Finset.mem_union.1 h with h | h <;> exact (Finset.mem_filter.1 h).1
    · intro h
      have hj := Finset.mem_range.1 h
      have op : (gateAt C j).op = .and ∨ (gateAt C j).op = .or := by rw [at_eq hj]; exact (hm _ (List.getElem_mem hj)).1
      exact Finset.mem_union.2 (op.imp (fun e => Finset.mem_filter.2 ⟨h,e⟩) (fun e => Finset.mem_filter.2 ⟨h,e⟩))
  rw [← Finset.card_union_of_disjoint hdis,hu,Finset.card_range]

theorem size_iff {n m : Nat} (owner : Fin n → Fin m) (hm : 2 ≤ m) (sur : Function.Surjective owner) (s : Nat) :
    (∃ C f g, Computes owner C f g ∧ C.size ≤ s) ↔ n+m-2 ≤ s := by
  constructor
  · rintro ⟨C,f,g,c,hs⟩; have := and_bound c; have := or_bound sur c; have := gate_partition C c.1; omega
  · intro hs; obtain ⟨C,f,g,c,e⟩ := upper owner hm sur; exact ⟨C,f,g,c,e ▸ hs⟩

end Block1573

namespace Block1573
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

def bits {n : Nat} (X : Finset (Fin n)) (i : Fin n) : Bool := decide (i ∈ X)

@[simp] theorem raw_false {n} (x : Fin n → Bool) : (raw x).getD n false = false := by
  simp [raw, List.getD_eq_getElem?_getD]
@[simp] theorem raw_true {n} (x : Fin n → Bool) : (raw x).getD (n+1) false = true := by
  simp [raw, List.getD_eq_getElem?_getD]

@[simp] theorem wire_var {n} (C : Circuit) (x : Fin n → Bool) (i : Fin n) : V C (raw x) i = x i :=
  (inp C _ _ (by have := i.isLt; rw [raw_len]; omega)).trans (raw_in ..)
@[simp] theorem wire_false {n} (C : Circuit) (x : Fin n → Bool) : V C (raw x) n = false :=
  (inp C _ _ (by rw [raw_len]; omega)).trans (raw_false x)
@[simp] theorem wire_true {n} (C : Circuit) (x : Fin n → Bool) : V C (raw x) (n+1) = true :=
  (inp C _ _ (by rw [raw_len]; omega)).trans (raw_true x)

@[simp] theorem wire_bits {n} (C : Circuit) (X : Finset (Fin n)) (i : Fin n) :
    V C (raw (bits X)) i = true ↔ i ∈ X := by rw [wire_var]; simp [bits]

theorem raw_mono {n} {x y : Fin n → Bool} (xy : ∀ i, x i = true → y i = true) (w : Nat) :
    (raw x).getD w false = true → (raw y).getD w false = true := by
  intro h; by_contra h'
  have e : (raw x).getD w false ≠ (raw y).getD w false := fun hxy => h' (hxy ▸ h)
  obtain ⟨i,rfl,_⟩ := diff_var e
  rw [raw_in] at h h'; exact h' (xy i h)

theorem wire_mono {n} {C : Circuit} (hm : Monotone2 C) (hb : ReadsBack (n+2) C)
    {x y : Fin n → Bool} (xy : ∀ i, x i = true → y i = true) (w : Nat) :
    V C (raw x) w = true → V C (raw y) w = true := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases hin : w < n+2
    · rw [inp _ _ _ (by simpa using hin), inp _ _ _ (by simpa using hin)]
      exact raw_mono xy w
    by_cases hw : w < n+2+C.size
    · let j := w-(n+2)
      have he : w = (n+2)+j := by dsimp [j]; omega
      have hj : j < C.size := by omega
      have op : (gateAt C j).op = .and ∨ (gateAt C j).op = .or := by
        rw [at_eq hj]; exact (hm _ (List.getElem_mem hj)).1
      have use (i) (hi : i ∈ (gateAt C j).inputs) := ih i (by have := hb j hj i hi; omega)
      rw [he, eval _ _ (raw_len x) hj hb, eval _ _ (raw_len y) hj hb]
      rcases op with op | op
      · simp only [op, GateOp.eval, List.all_eq_true, id_eq]
        intro h v hv
        obtain ⟨i,hi,rfl⟩ := List.mem_map.1 hv
        exact use i hi (h _ (List.mem_map_of_mem hi))
      · simp only [op, GateOp.eval, List.any_eq_true, List.mem_map, exists_exists_and_eq_and, id_eq]
        rintro ⟨i,hi,hv⟩; exact ⟨i,hi,use i hi hv⟩
    · have hlen : (C.wires (raw x)).length ≤ w := by
        have := len C.gates (raw x); change (C.wires (raw x)).length = _ at this
        rw [raw_len] at this; change ¬ w < n+2+C.gates.length at hw; omega
      unfold V; rw [List.getD_eq_default _ _ hlen]; simp

theorem bits_mono {n} {C : Circuit} (hm : Monotone2 C) (hb : ReadsBack (n+2) C)
    {X Y : Finset (Fin n)} (sub : X ⊆ Y) (w : Nat) :
    V C (raw (bits X)) w = true → V C (raw (bits Y)) w = true :=
  wire_mono hm hb (by simpa only [bits,decide_eq_true_eq] using (fun i hi => sub (x := i) hi)) w

@[simp] theorem block_bits_iff {n m} (owner : Fin n → Fin m) (i : Fin m) (X : Finset (Fin n)) :
    block owner i (bits X) = true ↔ fiber owner i ⊆ X := by
  classical
  simp only [block,bits,decide_eq_true_eq]
  change _ ↔ ∀ ⦃j⦄, j ∈ fiber owner i → j ∈ X
  simp [fiber]

@[simp] theorem union_bits_iff {n m} (owner : Fin n → Fin m) (X : Finset (Fin n)) :
    unionFn owner (bits X) = true ↔ ∃ i, fiber owner i ⊆ X := by
  classical simp [unionFn]

@[simp] theorem all_bits_iff {n} (X : Finset (Fin n)) :
    (List.ofFn (bits X)).all id = true ↔ X = Finset.univ := by
  simp [List.all_eq_true,bits,Finset.eq_univ_iff_forall]

end Block1573

namespace Struct1573
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open Relation

private theorem length_count (l : List ℕ) (S : Finset ℕ) (h : ∀ i ∈ l, i ∈ S) :
    l.length = ∑ w ∈ S, l.count w := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have ht := ih (fun i hi => h i (by simp [hi]))
    simp only [List.length_cons, List.count_cons, Finset.sum_add_distrib]
    rw [← ht]
    simp [ha]

def OrEdge (B : ℕ) (C : Circuit) (O : Finset ℕ) (u v : ℕ) : Prop :=
  ∃ j ∈ O, v = B+j ∧ u ∈ (gateAt C j).inputs

noncomputable def cone (B : ℕ) (C : Circuit) (O : Finset ℕ) (g : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (B+C.size)).filter (fun v => ReflTransGen (OrEdge B C O) v g)

noncomputable def active (B : ℕ) (C : Circuit) (O : Finset ℕ) (g : ℕ) : Finset ℕ := by
  classical
  exact O.filter (fun j => B+j ∈ cone B C O g)

noncomputable def leaves (B : ℕ) (C : Circuit) (O : Finset ℕ) (g : ℕ) : Finset ℕ :=
  cone B C O g \ O.image (B+·)

private theorem root_mem {B g : ℕ} {C : Circuit} {O : Finset ℕ} (hg : g < B+C.size) :
    g ∈ cone B C O g := by classical exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hg, .refl⟩

private theorem gate_mem {B g : ℕ} {C : Circuit} {O : Finset ℕ} (j : ℕ) :
    j ∈ active B C O g ↔ j ∈ O ∧ B+j ∈ cone B C O g := by classical exact Finset.mem_filter

private theorem fanin_mem {B g j : ℕ} {C : Circuit} {O : Finset ℕ} (hb : ReadsBack B C)
    (hO : ∀ j ∈ O, j < C.size) (hj : j ∈ active B C O g) {u : ℕ}
    (hu : u ∈ (gateAt C j).inputs) : u ∈ cone B C O g := by
  classical
  obtain ⟨ho, hv⟩ := (gate_mem j).mp hj
  have hp : ReflTransGen (OrEdge B C O) (B+j) g := (Finset.mem_filter.mp hv).2
  have he : OrEdge B C O u (B+j) := ⟨j, ho, rfl, hu⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hb j (hO j ho) u hu; have := hO j ho; omega), hp.head he⟩

theorem saturated_tree {B g : ℕ} {C : Circuit} {O : Finset ℕ} (hb : ReadsBack B C)
    (hg : g < B+C.size) (hO : ∀ j ∈ O, j < C.size)
    (hop : ∀ j ∈ O, (gateAt C j).op = .or ∧ (gateAt C j).inputs.length ≤ 2)
    (hc : O.card+1 ≤ (leaves B C O g).card) :
    IsOrTree B C O (leaves B C O g) g ∧ O = active B C O g ∧ (leaves B C O g).card = O.card+1 := by
  classical
  let U := cone B C O g
  let R := active B C O g
  let L := leaves B C O g
  have hr : g ∈ U := root_mem hg
  have hRO : R ⊆ O := fun _ hj => ((gate_mem _).mp hj).1
  have part : U = L ∪ R.image (B+·) := by
    ext v
    simp only [Finset.mem_union, Finset.mem_image]
    constructor
    · intro hv
      by_cases hi : v ∈ O.image (B+·)
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
        exact Or.inr ⟨j, (gate_mem _).mpr ⟨hj,hv⟩, rfl⟩
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨hv, hi⟩)
    · rintro (hv|⟨j,hj,rfl⟩)
      · exact (Finset.mem_sdiff.mp hv).1
      · exact ((gate_mem _).mp hj).2
  have dis : Disjoint L (R.image (B+·)) := by
    rw [Finset.disjoint_left]
    intro v hv hi
    exact (Finset.mem_sdiff.mp hv).2 (Finset.image_subset_image hRO hi)
  have hcard : U.card = L.card + R.card := by
    rw [part, Finset.card_union_of_disjoint dis, Finset.card_image_of_injective _ (fun a b h => by omega)]
  have inputs (j) (hj : j ∈ R) (u) (hu : u ∈ (gateAt C j).inputs) : u ∈ U :=
    fanin_mem hb hO hj hu
  have hsum : ∑ j ∈ R, (gateAt C j).inputs.length = ∑ v ∈ U, readsIn C R v := by
    rw [Finset.sum_congr rfl (fun j hj => length_count _ U (inputs j hj)), Finset.sum_comm]
    rfl
  let demand := fun v : ℕ => if v = g then 0 else 1
  have hdem : ∀ v ∈ U, demand v ≤ readsIn C R v := by
    intro v hv
    by_cases eq : v = g
    · simp [demand,eq]
    · have hp : ReflTransGen (OrEdge B C O) v g := (Finset.mem_filter.mp hv).2
      obtain ⟨t, ⟨j,hj,rfl,hin⟩, ht⟩ := hp.cases_head.resolve_left eq
      have hjr : j ∈ R := (gate_mem _).mpr ⟨hj,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hO j hj; omega),ht⟩⟩
      have hcpos := List.count_pos_iff.mpr hin
      have hle := Finset.single_le_sum (s := R) (f := fun k => (gateAt C k).inputs.count v) (fun _ _ => Nat.zero_le _) hjr
      simpa [demand, eq, readsIn] using (show 1 ≤ ∑ k ∈ R, (gateAt C k).inputs.count v by omega)
  have hdtotal : (∑ v ∈ U, demand v)+1 = U.card := by
    rw [← Finset.add_sum_erase U demand hr]
    have e : ∀ v ∈ U.erase g, demand v = 1 := fun v hv => ite_eq_right (Finset.ne_of_mem_erase hv)
    rw [Finset.sum_congr rfl e]
    simpa [demand] using Finset.card_erase_add_one hr
  have hrle := Finset.card_le_card hRO
  have ds := Finset.sum_le_sum hdem
  have cap : (∑ j ∈ R, (gateAt C j).inputs.length) ≤ ∑ _j ∈ R, 2 :=
    Finset.sum_le_sum fun j hj => (hop j (hRO hj)).2
  have cap' : (∑ j ∈ R, (gateAt C j).inputs.length) ≤ R.card * 2 := by simpa using cap
  change O.card+1 ≤ L.card at hc
  have hsat : ∑ v ∈ U, demand v = ∑ v ∈ U, readsIn C R v := by omega
  have hsat' : ∑ j ∈ R, (gateAt C j).inputs.length = ∑ _j ∈ R, 2 := by simp; omega
  have heq : R = O := Finset.eq_of_subset_of_card_le hRO (by omega)
  have hread := (Finset.sum_eq_sum_iff_of_le hdem).mp hsat
  have hlen := (Finset.sum_eq_sum_iff_of_le (fun j hj => (hop j (hRO hj)).2)).mp hsat'
  refine ⟨?_, heq.symm, (show L.card = O.card+1 by omega)⟩
  change IsOrTree B C O L g
  rw [← heq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj
    refine ⟨(hop j (hRO hj)).1, hlen j hj, ?_⟩
    intro u hu
    have hv := inputs j hj u hu
    rw [part] at hv
    rcases Finset.mem_union.mp hv with h | h
    · exact Or.inl h
    · obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp h
      exact Or.inr ⟨by omega, by simpa using hk⟩
  · intro w hw
    refine ⟨?_, (hread w (Finset.mem_sdiff.mp hw).1).symm⟩
    rintro ⟨hh,hj⟩
    exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_image.mpr ⟨_, hRO hj, by omega⟩)
  · intro j hj
    exact (hread _ ((gate_mem _).mp hj).2).symm
  · split_ifs with h
    · apply Finset.eq_singleton_iff_unique_mem.mpr
      constructor
      · have hg' := hr; rw [part,h] at hg'; simpa using hg'
      · intro v hv
        have hp : ReflTransGen (OrEdge B C O) v g := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).2
        rcases hp.cases_head with eq | ⟨_,⟨j,hj,rfl,_⟩,_⟩
        · exact eq
        · have : j ∈ (∅ : Finset ℕ) := h ▸ heq.symm ▸ hj
          simp at this
    · by_contra! hn
      have hgleaf : g ∈ L := by
        have hu := hr; rw [part] at hu
        exact (Finset.mem_union.mp hu).resolve_right (by rintro hi; obtain ⟨j,hj,e⟩ := Finset.mem_image.mp hi; exact hn j hj e.symm)
      obtain ⟨j,hj⟩ := Finset.nonempty_iff_ne_empty.mpr h
      have hp : ReflTransGen (OrEdge B C O) (B+j) g := (Finset.mem_filter.mp ((gate_mem _).mp hj).2).2
      rcases hp.cases_tail with e | ⟨t,_,k,hk,e,_⟩
      · exact (Finset.mem_sdiff.mp hgleaf).2 (Finset.mem_image.mpr ⟨j,hRO hj,e.symm⟩)
      · exact (Finset.mem_sdiff.mp hgleaf).2 (Finset.mem_image.mpr ⟨k,hk,e.symm⟩)

theorem cone_semantics {B g : ℕ} {C : Circuit} {O : Finset ℕ} (hb : ReadsBack B C)
    (hg : g < B+C.size) (hO : ∀ j ∈ O, j < C.size) (V : ℕ → Prop)
    (hor : ∀ j ∈ O, V (B+j) ↔ ∃ u ∈ (gateAt C j).inputs, V u) :
    V g ↔ ∃ u ∈ leaves B C O g, V u := by
  classical
  constructor
  · have aux (v : ℕ) (hv : v ∈ cone B C O g) (hv' : V v) : ∃ u ∈ leaves B C O g, V u := by
      induction v using Nat.strong_induction_on with
      | ind v ih =>
        by_cases h : v ∈ O.image (B+·)
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
          obtain ⟨u, hu, hVu⟩ := (hor j hj).mp hv'
          exact ih u (hb j (hO j hj) u hu) (fanin_mem hb hO ((gate_mem _).mpr ⟨hj,hv⟩) hu) hVu
        · exact ⟨v, Finset.mem_sdiff.mpr ⟨hv,h⟩, hv'⟩
    exact aux g (root_mem hg)
  · rintro ⟨v, hv, hV⟩
    have hp : ReflTransGen (OrEdge B C O) v g := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).2
    clear hv hg
    induction hp with
    | refl => exact hV
    | tail _ he ih =>
      obtain ⟨j,hj,rfl,hu⟩ := he
      exact (hor j hj).mpr ⟨_,hu,ih⟩

def fiber {n m : ℕ} (owner : Fin n → Fin m) (i : Fin m) := Finset.univ.filter (fun a => owner a = i)

private theorem fiber_le_iff {n m : ℕ} {owner : Fin n → Fin m} (hs : Function.Surjective owner) (i k : Fin m) :
    fiber owner i ⊆ fiber owner k ↔ i = k := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := hs i
    have hin : a ∈ fiber owner i := by simp [fiber,ha]
    simpa [fiber,ha] using h hin
  · rintro rfl; exact Finset.Subset.rfl

theorem block_witnesses {n m : ℕ} {owner : Fin n → Fin m} (hs : Function.Surjective owner)
    {L : Finset ℕ} {V : ℕ → Finset (Fin n) → Prop}
    (hsem : ∀ X, (∃ i, fiber owner i ⊆ X) ↔ ∃ v ∈ L, V v X)
    (hpure : ∀ v ∈ L, (∀ X, ¬ V v X) ∨ ∃ S, ∀ X, V v X ↔ S ⊆ X) :
    ∃ w : Fin m → ℕ, Function.Injective w ∧ (∀ i, w i ∈ L) ∧
      ∀ i X, V (w i) X ↔ fiber owner i ⊆ X := by
  classical
  have aux (i : Fin m) : ∃ w ∈ L, ∀ X, V w X ↔ fiber owner i ⊆ X := by
    obtain ⟨w, hw, hwX⟩ := (hsem (fiber owner i)).mp ⟨i, Finset.Subset.rfl⟩
    rcases hpure w hw with hf | ⟨S, hS⟩
    · exact False.elim (hf _ hwX)
    have hSi := (hS _).mp hwX
    obtain ⟨k,hk⟩ := (hsem S).mpr ⟨w,hw,(hS S).mpr Finset.Subset.rfl⟩
    have hki := (fiber_le_iff hs k i).mp (hk.trans hSi)
    subst k
    exact ⟨w,hw,by simpa [Finset.Subset.antisymm hSi hk] using hS⟩
  choose w hw h using aux
  refine ⟨w, ?_, hw, h⟩
  intro i k heq
  apply (fiber_le_iff hs i k).mp
  apply (h i _).mp
  rw [heq]
  exact (h k _).mpr Finset.Subset.rfl

theorem block_tree {B g n m : ℕ} {owner : Fin n → Fin m} (hs : Function.Surjective owner)
    {C : Circuit} {O : Finset ℕ} (hb : ReadsBack B C) (hg : g < B+C.size)
    (hO : ∀ j ∈ O, j < C.size) (hop : ∀ j ∈ O, (gateAt C j).op = .or ∧ (gateAt C j).inputs.length ≤ 2)
    (hbudget : O.card+1 ≤ m) (V : ℕ → Finset (Fin n) → Prop)
    (hor : ∀ j ∈ O, ∀ X, V (B+j) X ↔ ∃ u ∈ (gateAt C j).inputs, V u X)
    (hgval : ∀ X, V g X ↔ ∃ i, fiber owner i ⊆ X)
    (hpure : ∀ v ∈ leaves B C O g, (∀ X, ¬ V v X) ∨ ∃ S, ∀ X, V v X ↔ S ⊆ X) :
    ∃ w : Fin m → ℕ, Function.Injective w ∧ (Finset.univ.image w = leaves B C O g) ∧
      (∀ i X, V (w i) X ↔ fiber owner i ⊆ X) ∧ IsOrTree B C O (Finset.univ.image w) g := by
  classical
  obtain ⟨w,inj,hw,h⟩ := block_witnesses hs (fun X => (hgval X).symm.trans
    (cone_semantics hb hg hO (fun v => V v X) (fun j hj => hor j hj X))) hpure
  have sub : Finset.univ.image w ⊆ leaves B C O g := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    exact hw i
  have card : (Finset.univ.image w).card = m := by rw [Finset.card_image_of_injective _ inj]; simp
  have hle := Finset.card_le_card sub
  have ⟨tree, _, card'⟩ := saturated_tree hb hg hO hop (by omega)
  have eq := Finset.eq_of_subset_of_card_le sub (by omega)
  exact ⟨w,inj,eq,h,by rwa [eq]⟩

theorem exit_classification {E : ℕ → ℕ → Prop} {isOr : ℕ → Prop} {W : ℕ → Prop} {f g : ℕ}
    (hg : isOr g) (hOR : ∀ v, isOr v → ¬ ReflTransGen E v f)
    (hroot : ∀ v, W v → ReflTransGen E v f ∧ ReflTransGen E v g ∧ ∃ b, E v b ∧ isOr b)
    (hborder : ∀ a b, E a b → ¬ isOr a → isOr b → W a)
    (hF : ∀ a b, E a b → ¬ isOr b → ReflTransGen E b f)
    (huniq : ∀ a b d, E a b → E a d → ¬ isOr b → ¬ isOr d → b = d)
    (hsink : ∀ b, E f b → isOr b) (v : ℕ) :
    let common := fun v => ReflTransGen E v f ∧ ReflTransGen E v g
    (common v ∧ (v = f ∨ v = g ∨ ∃ b, E v b ∧ ¬ common b)) ↔ W v := by
  dsimp only
  constructor
  · rintro ⟨⟨vf,vg⟩,he⟩
    have hn : ¬ isOr v := fun hv => hOR v hv vf
    obtain rfl | ⟨d,ed,dg⟩ := vg.cases_head
    · exact False.elim (hn hg)
    by_cases od : isOr d
    · exact hborder _ _ ed hn od
    rcases he with rfl | rfl | ⟨b,eb,nb⟩
    · exact False.elim (od (hsink d ed))
    · exact False.elim (hn hg)
    · by_cases ob : isOr b
      · exact hborder _ _ eb hn ob
      · obtain rfl := huniq v b d eb ed ob od
        exact False.elim (nb ⟨hF v b eb ob,dg⟩)
  · intro hw
    obtain ⟨vf,vg,b,eb,ob⟩ := hroot v hw
    exact ⟨⟨vf,vg⟩, Or.inr (Or.inr ⟨b,eb,fun h => hOR b ob h.1⟩)⟩

private theorem edge_mono {B : ℕ} {C : Circuit} {O : Finset ℕ} (hb : ReadsBack B C)
    (hO : ∀ j ∈ O, j < C.size) {u v : ℕ} (h : OrEdge B C O u v) : u < v := by
  obtain ⟨j,hj,rfl,hu⟩ := h
  exact hb j (hO _ hj) _ hu

private theorem mult_le_one {B g : ℕ} {C : Circuit} {O L : Finset ℕ}
    (t : IsOrTree B C O L g) {j a : ℕ} (hj : j ∈ O) (ha : a ∈ (gateAt C j).inputs) :
    readsIn C O a ≤ 1 := by
  rcases (t.1 j hj).2.2 a ha with h | ⟨hle,hidx⟩
  · rw [(t.2.1 a h).2]; split <;> omega
  · have q := t.2.2.1 _ hidx
    rw [show B+(a-B) = a by omega] at q
    rw [q]; split <;> omega

private theorem or_unique {B g : ℕ} {C : Circuit} {O L : Finset ℕ} (t : IsOrTree B C O L g) :
    Relator.RightUnique (OrEdge B C O) := by
  rintro a _ _ ⟨j,hj,rfl,ha⟩ ⟨k,hk,rfl,hb⟩
  by_contra! heq
  have hne : j ≠ k := by omega
  have h1 := mult_le_one t hj ha
  have hsub : ({j,k} : Finset ℕ) ⊆ O := by intro u hu; simp at hu; rcases hu with rfl | rfl <;> assumption
  have h2 := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun i => (gateAt C i).inputs.count a) hsub (by intros; omega)
  simp [hne] at h2
  have := List.count_pos_iff.mpr ha
  have := List.count_pos_iff.mpr hb
  unfold readsIn at h1
  omega

private theorem parents_distinct_ancestors {E : ℕ → ℕ → Prop} (uniq : Relator.RightUnique E)
    (lt : ∀ {a b}, E a b → a < b) {a b d r : ℕ} (ha : ReflTransGen E r a)
    (hb : ReflTransGen E r b) (ea : E a d) (eb : E b d) : a = b := by
  have up {i j : ℕ} (h : ReflTransGen E i j) : i ≤ j := by
    induction h with
    | refl => rfl
    | tail _ he ih => exact Nat.le_trans ih (lt he).le
  have half {i j : ℕ} (hi : E i d) (hj : E j d) (p : ReflTransGen E i j) : i = j := by
    rcases p.cases_head with eq | ⟨t,et,pt⟩
    · exact eq
    · have deq := uniq hi et
      have := up pt
      have := lt hj
      omega
  rcases ReflTransGen.total_of_right_unique uniq ha hb with h | h
  · exact half ea eb h
  · exact (half eb ea h).symm

theorem two_block_ancestors {B g m : ℕ} {C : Circuit} {O : Finset ℕ} {w : Fin m → ℕ}
    (hb : ReadsBack B C) (hO : ∀ j ∈ O, j < C.size) (t : IsOrTree B C O (Finset.univ.image w) g)
    {j : ℕ} (hj : j ∈ O) : ∃ i k : Fin m, i ≠ k ∧ ReflTransGen (OrEdge B C O) (w i) (B+j) ∧
      ReflTransGen (OrEdge B C O) (w k) (B+j) := by
  classical
  let P := fun v => v ∈ Finset.univ.image w ∨ ∃ k ∈ O, v = B+k
  have child (k) (hk : k ∈ O) (a) (ha : a ∈ (gateAt C k).inputs) : P a := by
    rcases (t.1 k hk).2.2 _ ha with h | ⟨h,k'⟩
    · exact Or.inl h
    · exact Or.inr ⟨_,k',by omega⟩
  have anc (v : ℕ) (hv : P v) : ∃ i, ReflTransGen (OrEdge B C O) (w i) v := by
    induction v using Nat.strong_induction_on with
    | ind v ih =>
      rcases hv with h | ⟨k,hk,rfl⟩
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
        exact ⟨i,.refl⟩
      · have hl := (t.1 k hk).2.1
        obtain ⟨a,l,he⟩ := List.exists_cons_of_ne_nil (show (gateAt C k).inputs ≠ [] by intro eq; simp [eq] at hl)
        have ha : a ∈ (gateAt C k).inputs := by simp [he]
        have ed : OrEdge B C O a (B+k) := ⟨k,hk,rfl,ha⟩
        obtain ⟨i,h⟩ := ih a (edge_mono hb hO ed) (child k hk a ha)
        exact ⟨i,h.tail ed⟩
  obtain ⟨a,b,hab⟩ := List.length_eq_two.mp (t.1 j hj).2.1
  have ea : a ∈ (gateAt C j).inputs := by simp [hab]
  have eb : b ∈ (gateAt C j).inputs := by simp [hab]
  have e1 : OrEdge B C O a (B+j) := ⟨j,hj,rfl,ea⟩
  have e2 : OrEdge B C O b (B+j) := ⟨j,hj,rfl,eb⟩
  obtain ⟨i,hi⟩ := anc a (child j hj a ea)
  obtain ⟨k,hk⟩ := anc b (child j hj b eb)
  refine ⟨i,k,?_,hi.tail e1,hk.tail e2⟩
  rintro rfl
  have eq := parents_distinct_ancestors (or_unique t) (edge_mono hb hO) hi hk e1 e2
  have hcount := mult_le_one t hj ea
  have lower := Finset.single_le_sum (s:=O) (f:=fun u => (gateAt C u).inputs.count a) (fun _ _ => Nat.zero_le _) hj
  unfold readsIn at hcount
  simp [hab,← eq] at lower
  omega

theorem or_not_product {B g n m : ℕ} {owner : Fin n → Fin m}
    {C : Circuit} {O : Finset ℕ} {w : Fin m → ℕ} (hb : ReadsBack B C)
    (hO : ∀ j ∈ O, j < C.size) (t : IsOrTree B C O (Finset.univ.image w) g)
    {V : ℕ → Finset (Fin n) → Prop}
    (hor : ∀ j ∈ O, ∀ X, V (B+j) X ↔ ∃ u ∈ (gateAt C j).inputs, V u X)
    (hprod : ∀ i X, V (w i) X ↔ fiber owner i ⊆ X)
    (hzero : ∀ j ∈ O, ¬ V (B+j) ∅) {j : ℕ} (hj : j ∈ O) :
    ¬ ∃ S, ∀ X, V (B+j) X ↔ S ⊆ X := by
  obtain ⟨i,k,ne,hi,hk⟩ := two_block_ancestors hb hO t hj
  have up {a b : ℕ} {X : Finset (Fin n)} (p : ReflTransGen (OrEdge B C O) a b) (h : V a X) : V b X := by
    induction p with
    | refl => exact h
    | tail _ he ih =>
      obtain ⟨r,hr,rfl,hm⟩ := he
      exact (hor r hr X).mpr ⟨_,hm,ih⟩
  rintro ⟨S,hS⟩
  have si := (hS _).mp (up hi ((hprod i _).mpr Finset.Subset.rfl))
  have sk := (hS _).mp (up hk ((hprod k _).mpr Finset.Subset.rfl))
  apply hzero j hj ((hS _).mpr ?_)
  intro a ha
  have hai : owner a = i := (Finset.mem_filter.mp (si ha)).2
  have hak : owner a = k := (Finset.mem_filter.mp (sk ha)).2
  exact (ne (hai.symm.trans hak)).elim

theorem selected_products {n f : ℕ} {E : ℕ → ℕ → Prop} (uniq : Relator.RightUnique E)
    (lt : ∀ {a b}, E a b → a < b) (noRaw : ∀ {a b}, E a b → b < n → False) (V : ℕ → Finset (Fin n) → Prop)
    (mono : ∀ v X Y, X ⊆ Y → V v X → V v Y)
    (raw : ∀ a : Fin n, ∀ X, V a X ↔ a ∈ X)
    (suff : ∀ v, ReflTransGen E v f → n ≤ v → ∀ X, (∀ a, E a v → V a X) → V v X)
    (root : ∀ X, V f X → ∀ a : Fin n, a ∈ X) :
    ∀ v, ReflTransGen E v f → ∀ X, V v X ↔ ∀ a : Fin n, ReflTransGen E a.val v → a ∈ X := by
  classical
  let S (v : ℕ) := Finset.univ.filter (fun a : Fin n => ReflTransGen E a.val v)
  have Smem (v : ℕ) (a : Fin n) : a ∈ S v ↔ ReflTransGen E a.val v := by simp [S]
  have sub {a b : ℕ} (e : E a b) : S a ⊆ S b := fun i hi => (Smem _ _).mpr (((Smem _ _).mp hi).tail e)
  have lower (v : ℕ) : ReflTransGen E v f → ∀ X, S v ⊆ X → V v X := by
    induction v using Nat.strong_induction_on with
    | ind v ih =>
      intro vf X hX
      by_cases h : v < n
      · apply (raw ⟨v,h⟩ X).mpr
        exact hX ((Smem v ⟨v,h⟩).mpr .refl)
      · apply suff v vf (by omega) X
        intro a ea
        exact ih a (lt ea) (vf.head ea) X ((sub ea).trans hX)
  let P (v : ℕ) := ∀ X, V v X → S v ⊆ X
  have down {a b : ℕ} (e : E a b) (bf : ReflTransGen E b f) (pb : P b) : P a := by
    intro X hXa
    let Y := X ∪ (S b \ S a)
    by_cases small : b < n
    · intro i hi
      exact False.elim (noRaw e small)
    have hY : V b Y := by
      apply suff b bf (by omega) Y
      intro d ed
      by_cases eq : d = a
      · subst d; exact mono a X Y Finset.subset_union_left hXa
      · apply lower d (bf.head ed) Y
        intro i hi
        apply Finset.mem_union_right
        apply Finset.mem_sdiff.mpr
        refine ⟨sub ed hi, ?_⟩
        intro ha
        exact eq (parents_distinct_ancestors uniq lt ((Smem _ _).mp hi) ((Smem _ _).mp ha) ed e)
    have subY := pb Y hY
    intro i hi
    exact (Finset.mem_union.mp (subY (sub e hi))).resolve_right fun hm => (Finset.mem_sdiff.mp hm).2 hi
  have descend {a b : ℕ} (h : ReflTransGen E a b) : ReflTransGen E b f → P b → P a := by
    induction h with
    | refl => exact fun _ p => p
    | tail h he ih => exact fun bf pb => ih (bf.head he) (down he bf pb)
  intro v vf X
  have up := descend vf .refl (fun Z hZ i _ => root Z hZ i)
  exact ⟨fun hx i hi => up X hx ((Smem _ _).mpr hi), fun h => lower v vf X (fun i hi => h i ((Smem _ _).mp hi))⟩

namespace Selected
abbrev Edge (N : Nat) (K : Nat → Finset Nat) (u v : Nat) := ∃ j, v = N+j ∧ u ∈ K j
abbrev Tr (N : Nat) (K : Nat → Finset Nat) := Relation.ReflTransGen (Edge N K)

noncomputable def leaves (N root : Nat) (K : Nat → Finset Nat) : Finset Nat := by
  classical exact (Finset.range N).filter fun i => Tr N K i root
noncomputable def nodes (N sz root : Nat) (K : Nat → Finset Nat) : Finset Nat := by
  classical exact (Finset.range sz).filter fun j => Tr N K (N+j) root

theorem count_eq (N sz root : Nat) (K : Nat → Finset Nat) (branch : Nat → Prop) [DecidablePred branch]
    (hr : root < N+sz) (hk : ∀ j < sz, ∀ i ∈ K j, i < N+j)
    (hcap : ∀ j < sz, (K j).card ≤ (if branch j then 2 else 1)) :
    ((nodes N sz root K).filter branch).card + 1 ≤ (leaves N root K).card →
    (∀ j ∈ nodes N sz root K, (K j).card = (if branch j then 2 else 1)) ∧
    (∀ j ∈ nodes N sz root K, root ∉ K j) ∧
    (∀ j ∈ nodes N sz root K, ∀ k ∈ nodes N sz root K, ∀ u ∈ K j, u ∈ K k → j = k) := by
  intro heq
  classical
  let G := nodes N sz root K
  let L := leaves N root K
  let U := L ∪ G.image (N+·)
  have hcard : U.card = L.card + G.card := by
    have hd : Disjoint L (G.image (N+·)) := by
      simp only [Finset.disjoint_left, L, leaves, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      rintro _ ⟨hi, _⟩ ⟨j, _, rfl⟩; omega
    rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ (fun a b hab => by omega)]
  have dec : ∀ {a b}, Tr N K a b → b < N+sz → a ≤ b := by
    intro a b path
    induction path with
    | refl => simp
    | tail _ e ih => rcases e with ⟨j, rfl, hj⟩; intro hb; have h := hk j (by omega) _ hj; have := ih (by omega); omega
  have cover : U ⊆ insert root (G.biUnion K) := by
    intro i hi
    have reach : Tr N K i root := by
      rcases Finset.mem_union.1 hi with hi | hi
      · exact (Finset.mem_filter.1 hi).2
      · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.1 hi; exact (Finset.mem_filter.1 hj).2
    rcases Relation.ReflTransGen.cases_head reach with rfl | ⟨v, ⟨j, rfl, hmem⟩, path⟩
    · simp
    · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by have := dec path hr; omega), path⟩, hmem⟩)
  have cap : ∑ j ∈ G, (K j).card ≤ ∑ j ∈ G, (1 + if branch j then 1 else 0) := by
    refine Finset.sum_le_sum fun j hj => ?_
    have h := hcap j (Finset.mem_range.1 (Finset.mem_filter.1 hj).1)
    split_ifs at * <;> omega
  have h1 := Finset.card_le_card cover
  have h2 := Finset.card_insert_le root (G.biUnion K)
  have h3 : (G.biUnion K).card ≤ _ := Finset.card_biUnion_le
  rw [Finset.sum_add_distrib] at cap
  simp only [Finset.sum_const, Nat.nsmul_eq_mul, mul_one, Finset.sum_boole] at cap
  change (∑ j ∈ G, (K j).card) ≤ G.card + (G.filter branch).card at cap
  change (G.filter branch).card + 1 ≤ L.card at heq
  have tot : ∑ j ∈ G, (K j).card = ∑ j ∈ G, (if branch j then 2 else 1) := by
    have rep (j : ℕ) : (if branch j then 2 else 1) = 1 + if branch j then 1 else 0 := by split <;> rfl
    rw [Finset.sum_congr rfl (fun j _ => rep j), Finset.sum_add_distrib]
    simp only [Finset.sum_const, Nat.nsmul_eq_mul, mul_one, Finset.sum_boole]
    change _ = G.card + (G.filter branch).card
    omega
  have hcard' : (G.biUnion K).card = ∑ j ∈ G, (K j).card := by omega
  refine ⟨(Finset.sum_eq_sum_iff_of_le (fun j hj => hcap j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1))).mp tot, ?_, ?_⟩
  · intro j hj hroot
    have hmem : root ∈ G.biUnion K := Finset.mem_biUnion.mpr ⟨j,hj,hroot⟩
    rw [Finset.insert_eq_of_mem hmem] at h1
    omega
  · let T : Finset (Σ _ : ℕ, ℕ) := G.sigma K
    let snd : (Σ _ : ℕ, ℕ) → ℕ := fun x => x.2
    have image : T.image snd = G.biUnion K := by
      ext a
      constructor
      · rintro h
        obtain ⟨⟨j,u⟩,hj,rfl⟩ := Finset.mem_image.mp h
        exact Finset.mem_biUnion.mpr ⟨j,(Finset.mem_sigma.mp hj).1,(Finset.mem_sigma.mp hj).2⟩
      · intro h
        obtain ⟨j,hj,ha⟩ := Finset.mem_biUnion.mp h
        exact Finset.mem_image.mpr ⟨⟨j,a⟩,Finset.mem_sigma.mpr ⟨hj,ha⟩,rfl⟩
    have inj : Set.InjOn snd T := Finset.card_image_iff.mp (by rw [image,hcard',Finset.card_sigma])
    intro j hj k hk u hu hv
    have h := @inj ⟨j,u⟩ (Finset.mem_sigma.mpr ⟨hj,hu⟩) ⟨k,u⟩ (Finset.mem_sigma.mpr ⟨hk,hv⟩) rfl
    exact congrArg Sigma.fst h

end Selected

namespace Physical
open Block1573
local instance : DecidableEq GateOp := gateOpDecEq

abbrev B (n : ℕ) := n+2
noncomputable abbrev Ones (n : ℕ) := raw (fun _ : Fin n => true)
abbrev Value (C : Circuit) {n : ℕ} (v : ℕ) (X : Finset (Fin n)) :=
  V C (raw (fun a => decide (a ∈ X))) v = true
abbrev RawEdge (n : ℕ) (C : Circuit) (a b : ℕ) := ∃ j < C.size, b = B n + j ∧ a ∈ (gateAt C j).inputs
abbrev OrWire (n : ℕ) (C : Circuit) (a : ℕ) := ∃ j ∈ orG C, a = B n + j

structure Trace (n : ℕ) (C : Circuit) (f : ℕ) where
  E : ℕ → ℕ → Prop
  unique : Relator.RightUnique E
  lt : ∀ {a b}, E a b → a < b
  sub : ∀ {a b}, E a b → RawEdge n C a b
  active : ∀ {a b}, E a b → ReflTransGen E b f
  vars : ∀ a : Fin n, ReflTransGen E a.val f
  valid : ∀ a, ReflTransGen E a f → a < n ∨ ∃ j < C.size, a = B n + j
  branch : ∀ j ∈ andG C, ReflTransGen E (B n+j) f ∧ ∀ u ∈ (gateAt C j).inputs, E u (B n+j)
  binary : ∀ j ∈ andG C, ∃ a b, a ≠ b ∧ E a (B n+j) ∧ E b (B n+j)
  inhabited : ∀ v, ReflTransGen E v f → ∃ a : Fin n, ReflTransGen E a.val v
  sink : ∀ b, ¬ E f b
  suff : ∀ v, ReflTransGen E v f → n ≤ v → ∀ X : Finset (Fin n), (∀ a, E a v → Value C a X) → Value C v X

private theorem toTrace {n m : ℕ} {owner : Fin n → Fin m} {C : Circuit} {f g : ℕ}
    (hm : 2 ≤ m) (sur : Function.Surjective owner) (c : Computes owner C f g)
    (hsize : C.size ≤ n+m-2) : Nonempty (Trace n C f) := by
  classical
  let N := B n
  let cert := certificate true c.1 c.2.1 (raw_len (fun _ : Fin n => true))
  let K := cert.kids
  let G := Block1573.nodes N C.size f K
  let L := Block1573.leaves N f K
  let b (j : ℕ) := (gateAt C j).op = splitOp true
  let E := fun u v => ∃ j ∈ G, v = N+j ∧ u ∈ K j
  have hback (j : ℕ) (hj : j < C.size) (a : ℕ) (ha : a ∈ K j) : a < N+j := c.2.1 j hj a (cert.actual j hj a ha)
  have hrange (j : ℕ) (hj : j ∈ G) : j < C.size := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
  have hall : Finset.range n ⊆ L := fun i hi => allLeaves c cert ⟨i,Finset.mem_range.mp hi⟩
  have hAND : G.filter b ⊆ andG C := by
    intro j hj
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hrange _ h1),h2⟩
  have cnt := countCert N C.size f K b c.2.2.1 hback cert.cap
  change L.card ≤ (G.filter b).card + 1 at cnt
  have lo := Finset.card_le_card hall
  rw [Finset.card_range] at lo
  have ga := Finset.card_le_card hAND
  have ha := and_bound c
  have ho := or_bound sur c
  have hs := gate_partition C c.1
  have hleaves : Finset.range n = L := Finset.eq_of_subset_of_card_le hall (by rw [Finset.card_range]; omega)
  have hbranches : G.filter b = andG C := Finset.eq_of_subset_of_card_le hAND (by omega)
  have ⟨cards,sink,uni⟩ := Selected.count_eq N C.size f K b c.2.2.1 hback cert.cap (by change (G.filter b).card + 1 ≤ L.card; omega)
  have leq {a v : ℕ} (h : Block1573.Tr N K a v) : v < N+C.size → a ≤ v := by
    induction h with
    | refl => simp
    | tail _ e ih => obtain ⟨j,rfl,hj⟩ := e; intro hv; have h := hback j (by omega) _ hj; have := ih (by omega); omega
  have to0 {a v : ℕ} (h : ReflTransGen E a v) : Block1573.Tr N K a v := by
    induction h with
    | refl => rfl
    | tail _ he ih => obtain ⟨j,_,rfl,hj⟩ := he; exact ih.tail ⟨j,rfl,hj⟩
  have toE {a v : ℕ} (h : Block1573.Tr N K a v) : Block1573.Tr N K v f → ReflTransGen E a v := by
    induction h with
    | refl => exact fun _ => .refl
    | tail _ e ih =>
      intro vf
      obtain ⟨j,rfl,hj⟩ := e
      have mem : j ∈ G := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := leq vf c.2.2.1; dsimp [N,B] at *; omega),vf⟩
      exact (ih (vf.head ⟨j,rfl,hj⟩)).tail ⟨j,mem,rfl,hj⟩
  have allvars (a : Fin n) : ReflTransGen E a.val f := toE (Finset.mem_filter.mp (allLeaves c cert a)).2 .refl
  have valid (v : ℕ) (vf : ReflTransGen E v f) : v < n ∨ ∃ j < C.size, v = N+j := by
    have p := to0 vf
    by_cases hv : v < N
    · have hL : v ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv,p⟩
      exact Or.inl (Finset.mem_range.mp (hleaves.symm ▸ hL))
    · have := leq p c.2.2.1
      exact Or.inr ⟨v-N,by dsimp [N,B] at *; omega,by omega⟩
  have baseline (v : ℕ) (vf : ReflTransGen E v f) : V C (Ones n) v = true := by
    have down {a u : ℕ} (p : ReflTransGen E a u) : V C (Ones n) u = true → V C (Ones n) a = true := by
      induction p with
      | refl => exact id
      | tail _ e ih =>
        obtain ⟨j,hj,rfl,hk⟩ := e
        exact fun hx => ih ((cert.good j (hrange j hj) hx).1 _ hk)
    exact down vf (by rw [(c.2.2.2.2 _).1]; simp)
  have hasvar (v : ℕ) : ReflTransGen E v f → ∃ a : Fin n, ReflTransGen E a.val v := by
    induction v using Nat.strong_induction_on with
    | ind v ih =>
      intro vf
      obtain h | ⟨j,hj,rfl⟩ := valid v vf
      · exact ⟨⟨v,h⟩,.refl⟩
      · have mem : j ∈ G := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,to0 vf⟩
        have capj := cards j mem
        have pos : 0 < (K j).card := by split_ifs at capj <;> omega
        obtain ⟨a,ha⟩ := Finset.card_pos.mp pos
        have ed : E a (N+j) := ⟨j,mem,rfl,ha⟩
        obtain ⟨l,h⟩ := ih a (hback _ hj _ ha) (vf.head ed)
        exact ⟨l,h.tail ed⟩
  refine ⟨⟨E,?_,?_,?_,?_,allvars,valid,?_,?_,hasvar,?_,?_⟩⟩
  · rintro u _ _ ⟨j,hj,rfl,hu⟩ ⟨k,hk,rfl,hv⟩
    exact congrArg (N+·) (uni j hj k hk u hu hv)
  · rintro a _ ⟨j,hj,rfl,hk⟩; exact hback _ (hrange j hj) _ hk
  · rintro a _ ⟨j,hj,rfl,hk⟩; exact ⟨j,hrange j hj,rfl,cert.actual _ (hrange j hj) _ hk⟩
  · rintro a _ ⟨j,hj,rfl,_⟩; exact toE (Finset.mem_filter.mp hj).2 .refl
  · intro j hj
    have hj' : j ∈ G.filter b := hbranches.symm ▸ hj
    obtain ⟨mem,hop⟩ := Finset.mem_filter.mp hj'
    refine ⟨toE (Finset.mem_filter.mp mem).2 .refl, ?_⟩
    intro u hu
    refine ⟨j,mem,rfl,?_⟩
    change u ∈ cert.kids j
    rw [cert.full j (hrange _ mem) hop]; simpa using hu
  · intro j hj
    have hj' : j ∈ G.filter b := hbranches.symm ▸ hj
    obtain ⟨mem,hop⟩ := Finset.mem_filter.mp hj'
    have card2 : (K j).card = 2 := by simpa [hop] using cards j mem
    obtain ⟨a,ha,b',hb',ne⟩ := Finset.one_lt_card.mp (show 1 < (K j).card by omega)
    exact ⟨a,b',ne,⟨j,mem,rfl,ha⟩,⟨j,mem,rfl,hb'⟩⟩
  · rintro _ ⟨j,hj,rfl,hu⟩; exact sink j hj hu
  · intro v vf hv X hh
    obtain h | ⟨j,hj,rfl⟩ := valid v vf
    · omega
    · have mem : j ∈ G := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,to0 vf⟩
      exact (cert.good _ hj (baseline _ vf)).2 _ (raw_len _) (fun a ha => hh a ⟨j,mem,rfl,ha⟩)

abbrev HasTwo {n m : ℕ} (owner : Fin n → Fin m) (i : Fin m) := ∃ a b : Fin n, a ≠ b ∧ owner a = i ∧ owner b = i
abbrev Exit (n : ℕ) (C : Circuit) (f g v : ℕ) :=
  let common := fun a => ReflTransGen (RawEdge n C) a f ∧ ReflTransGen (RawEdge n C) a g
  common v ∧ (v = f ∨ v = g ∨ ∃ b, RawEdge n C v b ∧ ¬ common b)

theorem physical_structure {n m : ℕ} {owner : Fin n → Fin m} {C : Circuit} {f g : ℕ}
    (hm : 2 ≤ m) (sur : Function.Surjective owner) (c : Computes owner C f g) (hsize : C.size ≤ n+m-2)
    (mono : ∀ v (X Y : Finset (Fin n)), X ⊆ Y → Value C v X → Value C v Y)
    (var : ∀ a : Fin n, ∀ X : Finset (Fin n), Value C a.val X ↔ a ∈ X)
    (c0 : ∀ X : Finset (Fin n), ¬ Value C n X) (c1 : ∀ X : Finset (Fin n), Value C (n+1) X)
    (fv : ∀ X, Value C f X → ∀ a : Fin n, a ∈ X) (gv : ∀ X, Value C g X ↔ ∃ i, fiber owner i ⊆ X) :
    ∃ w : Fin m → Nat, Function.Injective w ∧
      (∀ i, w i < n+2+C.size ∧ (n+2 ≤ w i ↔ HasTwo owner i) ∧ ∀ X, Value C (w i) X ↔ fiber owner i ⊆ X) ∧
      (∀ v, Exit n C f g v ↔ ∃ i, w i = v) ∧ IsOrTree (B n) C (orG C) (Finset.univ.image w) g := by
  classical
  obtain ⟨tr⟩ := toTrace hm sur c hsize
  let O := orG C
  let N := B n
  let L := leaves N C O g
  let S (v : ℕ) := Finset.univ.filter (fun a : Fin n => ReflTransGen tr.E a.val v)
  have pprod (v) (vf : ReflTransGen tr.E v f) (X : Finset (Fin n)) : Value C v X ↔ S v ⊆ X := by
    have h := selected_products tr.unique tr.lt (n:=n) (by intro a b he hh; obtain ⟨j,_,rfl,_⟩ := tr.sub he; dsimp [B] at hh; omega) (Value C) mono var tr.suff fv v vf X
    simpa [S,Finset.subset_iff] using h
  have hO (j) (hj : j ∈ O) : j < C.size := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
  have op (j) (hj : j < C.size) : (gateAt C j).op = .and ∨ (gateAt C j).op = .or := by
    rw [at_eq hj]; exact (c.1 _ (List.getElem_mem hj)).1
  have ops (j) (hj : j ∈ O) : (gateAt C j).op = .or ∧ (gateAt C j).inputs.length ≤ 2 :=
    ⟨(Finset.mem_filter.mp hj).2, by rw [at_eq (hO _ hj)]; exact (c.1 _ (List.getElem_mem _)).2⟩
  have budget : O.card+1 ≤ m := by
    have := and_bound c; have := gate_partition C c.1; change (orG C).card + 1 ≤ m; omega
  have orval (j) (hj : j ∈ O) (X : Finset (Fin n)) : Value C (N+j) X ↔ ∃ a ∈ (gateAt C j).inputs, Value C a X := by
    unfold Value
    rw [Block1573.eval _ _ (raw_len _) (hO j hj) c.2.1, (ops _ hj).1]
    simp [GateOp.eval]
  have other {j : ℕ} (hj : j < C.size) (h : ¬OrWire n C (N+j)) : j ∈ andG C := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,(op j hj).resolve_right ?_⟩
    exact fun e => h ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,e⟩,rfl⟩
  have info {v : ℕ} (hl : v ∈ L) : v < N+C.size ∧ ¬OrWire n C v := by
    have h := Finset.mem_sdiff.mp hl
    refine ⟨Finset.mem_range.mp (Finset.mem_filter.mp h.1).1,?_⟩
    rintro ⟨j,hj,rfl⟩; exact h.2 (Finset.mem_image.mpr ⟨j,hj,rfl⟩)
  have hpure (v) (hl : v ∈ L) : (∀ X : Finset (Fin n), ¬Value C v X) ∨ ∃ A, ∀ X : Finset (Fin n), Value C v X ↔ A ⊆ X := by
    obtain ⟨bound,nor⟩ := info hl
    by_cases raw' : v < n
    · exact Or.inr ⟨S v,pprod v (tr.vars ⟨v,raw'⟩)⟩
    by_cases eq0 : v = n
    · subst v; exact Or.inl c0
    by_cases eq1 : v = n+1
    · subst v; exact Or.inr ⟨∅,fun X => ⟨fun _ => Finset.empty_subset _, fun _ => c1 X⟩⟩
    let j := v-N
    have e : v = N+j := by dsimp [j,N,B]; omega
    have hj : j < C.size := by omega
    have andj := other hj (e ▸ nor)
    exact Or.inr ⟨S v,pprod v (e ▸ (tr.branch j andj).1)⟩
  obtain ⟨w,inj,image,prod,tree⟩ := block_tree sur c.2.1 c.2.2.2.1 hO ops budget (Value C) orval gv hpure
  have labelled (i : Fin m) : w i ∈ L := by change w i ∈ leaves (n+2) C O g; rw [← image]; exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have sat := saturated_tree c.2.1 c.2.2.2.1 hO ops (by rw [← image,Finset.card_image_of_injective _ inj]; simpa using budget)
  have ozero (j : ℕ) (hj : j ∈ O) : ¬Value C (N+j) (∅ : Finset (Fin n)) := by
    have act : j ∈ active N C O g := sat.2.1 ▸ hj
    have reach : ReflTransGen (OrEdge N C O) (N+j) g := (Finset.mem_filter.mp ((gate_mem _).mp act).2).2
    have up {a b : ℕ} (h : ReflTransGen (OrEdge N C O) a b) : Value C a (∅ : Finset (Fin n)) → Value C b (∅ : Finset (Fin n)) := by
      induction h with
      | refl => exact id
      | tail _ he ih => obtain ⟨k,hk,rfl,mem⟩ := he; exact fun hv => (orval k hk _).mpr ⟨_,mem,ih hv⟩
    intro van
    obtain ⟨i,im⟩ := (gv _).mp (up reach van)
    obtain ⟨a,ha⟩ := sur i
    have hfa : a ∈ fiber owner i := by simp [fiber,ha]
    simpa using im hfa
  have selected_not_or (v : ℕ) (vf : ReflTransGen tr.E v f) : ¬OrWire n C v := by
    rintro ⟨j,hj,rfl⟩
    exact or_not_product c.2.1 hO tree orval prod ozero hj ⟨_,pprod _ vf⟩
  have actual {a b : ℕ} (h : ReflTransGen tr.E a b) : ReflTransGen (RawEdge n C) a b := by
    induction h with
    | refl => rfl
    | tail _ he ih => exact ih.tail (tr.sub he)
  have close {a b : ℕ} (he : RawEdge n C a b) (norb : ¬OrWire n C b) : tr.E a b := by
    obtain ⟨j,hj,rfl,hmem⟩ := he
    exact (tr.branch j (other hj norb)).2 a hmem
  have physicalF {a : ℕ} (h : ReflTransGen (RawEdge n C) a f) : ReflTransGen tr.E a f := by
    have aux {u v : ℕ} (p : ReflTransGen (RawEdge n C) u v) : ReflTransGen tr.E v f → ReflTransGen tr.E u f := by
      induction p with
      | refl => exact id
      | tail _ he ih => exact fun vf => ih (vf.head (close he (selected_not_or _ vf)))
    exact aux h .refl
  have classify (i : Fin m) : w i < n ∨ ∃ j ∈ andG C, w i = N+j := by
    obtain ⟨bound,nor⟩ := info (labelled i)
    by_cases h : w i < n
    · exact Or.inl h
    have n0 : w i ≠ n := by intro e; have h1 := (prod i Finset.univ).mpr (Finset.subset_univ _); rw [e] at h1; exact c0 _ h1
    have n1 : w i ≠ n+1 := by
      intro e; have h1 := (prod i ∅).mp (e ▸ c1 ∅)
      obtain ⟨a,ha⟩ := sur i
      have hfa : a ∈ fiber owner i := by simp [fiber,ha]
      simpa using h1 hfa
    let j := w i-N
    have e : w i = N+j := by dsimp [j,N,B]; omega
    exact Or.inr ⟨j,other (by omega) (e ▸ nor),e⟩
  have sel (i : Fin m) : ReflTransGen tr.E (w i) f := by
    obtain h | ⟨j,hj,e⟩ := classify i
    · exact tr.vars ⟨w i,h⟩
    · simpa [e] using (tr.branch j hj).1
  have gor : OrWire n C g := by
    have non : O ≠ ∅ := by intro z; have h := or_bound sur c; change m ≤ O.card+1 at h; rw [z] at h; simp at h; omega
    simpa [non] using tree.2.2.2
  have pathOr {a b : ℕ} (p : ReflTransGen (OrEdge N C O) a b) : ReflTransGen (RawEdge n C) a b := by
    induction p with
    | refl => rfl
    | tail _ e ih => obtain ⟨j,hj,rfl,mem⟩ := e; exact ih.tail ⟨j,hO j hj,rfl,mem⟩
  refine ⟨w,inj,?_,?_,tree⟩
  · intro i
    refine ⟨(info (labelled i)).1,?_,prod i⟩
    constructor
    · intro hv
      obtain h | ⟨j,hj,e⟩ := classify i
      · dsimp [B] at *; omega
      obtain ⟨a,b,ne,ea,eb⟩ := tr.binary j hj
      obtain ⟨p,pa⟩ := tr.inhabited a ((tr.branch j hj).1.head ea)
      obtain ⟨q,qb⟩ := tr.inhabited b ((tr.branch j hj).1.head eb)
      have belong (u : Fin n) (path : ReflTransGen tr.E u.val (N+j)) : owner u = i := by
        have hV := (prod i _).mpr Finset.Subset.rfl
        have hsub := (pprod _ (sel i) _).mp hV
        have hmS : u ∈ S (w i) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,e ▸ path⟩
        exact (Finset.mem_filter.mp (hsub hmS)).2
      exact ⟨p,q,by rintro rfl; exact ne (parents_distinct_ancestors tr.unique tr.lt pa qb ea eb),belong _ (pa.tail ea),belong _ (qb.tail eb)⟩
    · rintro ⟨a,b,ne,ha,hb⟩
      obtain h | ⟨j,_,e⟩ := classify i
      · let k : Fin n := ⟨w i,h⟩
        have vk : Value C (w i) {k} := (var k _).mpr (Finset.mem_singleton_self _)
        have sub := (prod i _).mp vk
        have ea : a = k := Finset.mem_singleton.mp (sub (by simp [fiber,ha]))
        have eb : b = k := Finset.mem_singleton.mp (sub (by simp [fiber,hb]))
        exact (ne (ea.trans eb.symm)).elim
      · rw [e]; exact Nat.le_add_right _ _
  · intro v
    apply exit_classification (isOr:=OrWire n C) gor
    · exact fun a oa h => selected_not_or a (physicalF h) oa
    · rintro a ⟨i,rfl⟩
      have reach : ReflTransGen (OrEdge N C O) (w i) g := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (labelled i)).1).2
      refine ⟨actual (sel i),pathOr reach,?_⟩
      obtain eq | ⟨b,⟨j,hj,rfl,mem⟩,_⟩ := reach.cases_head
      · exact ((info (labelled i)).2 (eq ▸ gor)).elim
      · exact ⟨_,⟨j,hO j hj,rfl,mem⟩,⟨j,hj,rfl⟩⟩
    · rintro a b ⟨j,hj,rfl,mem⟩ na ⟨k,hk,eq⟩
      have jk : j = k := by omega
      subst k
      rcases (tree.1 j hk).2.2 _ mem with hw | ⟨le',hidx⟩
      · obtain ⟨i,_,e⟩ := Finset.mem_image.mp hw; exact ⟨i,e⟩
      · exact (na ⟨_,hidx,by change a = n+2+(a-(n+2)); change n+2 ≤ a at le'; omega⟩).elim
    · intro a b he nb; exact actual (tr.active (close he nb))
    · intro a b d eb ed nb nd; exact tr.unique (close eb nb) (close ed nd)
    · intro b eb; by_contra nb; exact tr.sink _ (close eb nb)

end Physical
end Struct1573
end PEqualNP.Outside.L_lib_1573_aux

open PEqualNP.Outside.L_lib_1573_aux in
theorem PEqualNP.Outside.L_lib_1573 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ (n m : Nat) (owner : Fin n → Fin m), 2 ≤ m → Function.Surjective owner →
  let raw := fun x : Fin n → Bool => List.ofFn x ++ [false, true]
  let block := fun (i : Fin m) (x : Fin n → Bool) => decide (∀ j, owner j = i → x j = true)
  let computes := fun (C : PEqualNP.CircuitLowerBounds.Circuit) (f g : Nat) =>
    PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+2) C ∧
    f < n+2+C.size ∧ g < n+2+C.size ∧ ∀ x : Fin n → Bool,
      let values := C.wires (raw x)
      values.getD f false = (List.ofFn x).all id ∧
      values.getD g false = decide (∃ i, block i x = true)
  (∀ s : Nat, (∃ C f g, computes C f g ∧ C.size ≤ s) ↔ n+m-2 ≤ s) ∧
  ∀ (C : PEqualNP.CircuitLowerBounds.Circuit) (f g : Nat),
    computes C f g → C.size ≤ n+m-2 →
    let gate := PEqualNP.MetaComplexity.NestedCover.gateAt C
    let edge := fun a b : Nat => ∃ j < C.size, b = n+2+j ∧ a ∈ (gate j).inputs
    let common := fun a : Nat => Relation.ReflTransGen edge a f ∧ Relation.ReflTransGen edge a g
    let exitWire := fun a : Nat => common a ∧ (a = f ∨ a = g ∨ ∃ b, edge a b ∧ ¬ common b)
    let ors := (Finset.range C.size).filter (fun j => (gate j).op = .or)
    ∃ w : Fin m → Nat, Function.Injective w ∧
      (∀ i, w i < n+2+C.size ∧
        (n+2 ≤ w i ↔ ∃ a b : Fin n, a ≠ b ∧ owner a = i ∧ owner b = i) ∧
        ∀ x : Fin n → Bool, (C.wires (raw x)).getD (w i) false = block i x) ∧
      (∀ v : Nat, exitWire v ↔ ∃ i, w i = v) ∧
      PEqualNP.MetaComplexity.NestedCover.IsOrTree (n+2) C ors (Finset.univ.image w) g) := by

  intro n m owner hm sur
  dsimp only
  constructor
  · intro s
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    have same (x : Fin n → Bool) :
        decide (∃ i : Fin m, decide (∀ j : Fin n, owner j = i → x j = true) = true) = Block1573.unionFn owner x := by
      apply Bool.eq_iff_iff.mpr
      simp only [Block1573.unionFn, Block1573.block, decide_eq_true_eq]
    simpa only [Block1573.Computes, Block1573.raw, Block1573.V, same] using Block1573.size_iff owner hm sur s
  intro C f g c hsize
  have comp : Block1573.Computes owner C f g := by simpa [Block1573.Computes,Block1573.V,Block1573.raw,Block1573.unionFn,Block1573.block] using c
  obtain ⟨w,inj,p,ex,t⟩ := Struct1573.Physical.physical_structure hm sur comp hsize
    (fun v _ _ sub => Block1573.bits_mono c.1 c.2.1 sub v)
    (fun i X => Block1573.wire_bits C X i)
    (fun X h => by change Block1573.V C _ n = true at h; rw [Block1573.wire_false] at h; contradiction)
    (fun X => Block1573.wire_true C (Block1573.bits X))
    (fun X h a => by
      change Block1573.V C (Block1573.raw (Block1573.bits X)) f = true at h
      rw [(comp.2.2.2.2 _).1] at h
      rw [(Block1573.all_bits_iff X).mp h]; exact Finset.mem_univ _)
    (fun X => by
      change Block1573.V C (Block1573.raw (Block1573.bits X)) g = true ↔ _
      rw [(comp.2.2.2.2 _).2]; exact Block1573.union_bits_iff owner X)
  refine ⟨w,inj,?_,ex,?_⟩
  case refine_2 =>
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    have eqO : ((Finset.range C.size).filter (fun j => (PEqualNP.MetaComplexity.NestedCover.gateAt C j).op = .or)) = Block1573.orG C := by
      ext j; simp only [Block1573.orG,Finset.mem_filter]
    rw [eqO]
    convert t using 1
    ext a
    simp only [Finset.mem_image]
  intro i
  obtain ⟨bound,two,prod⟩ := p i
  refine ⟨bound,two,?_⟩
  intro x
  let X := Finset.univ.filter (fun a : Fin n => x a = true)
  have hx : Block1573.bits X = x := by funext a; simp [Block1573.bits,X]
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  have rhs : Block1573.block owner i x = decide (∀ j : Fin n, owner j = i → x j = true) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Block1573.block,decide_eq_true_eq]
  rw [← rhs]
  change Block1573.V C (Block1573.raw x) (w i) = Block1573.block owner i x
  rw [← hx]
  exact Bool.eq_iff_iff.mpr ((prod X).trans (Block1573.block_bits_iff owner i X).symm)

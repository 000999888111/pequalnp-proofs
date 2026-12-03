import PEqualNP.Defs
import Mathlib.Combinatorics.Hall.Basic

namespace PEqualNP.Outside.L_meta_60933_aux

variable {n : Nat}
abbrev V (n : Nat) := Fin n
abbrev Mask (n : Nat) := Finset (V n × V n)
abbrev Perm (n : Nat) := Equiv.Perm (V n)

def good (E X : Mask n) (p : Perm n) := ∀ i, (i,p i) ∈ E ∪ X

def perms (E X : Mask n) := Finset.univ.filter (fun p : Perm n => ∀ i, (i,p i) ∈ E ∪ X)

theorem memp {E X : Mask n} {p : Perm n} : p ∈ perms E X ↔ good E X p := by
  simp [perms, good]

theorem noPerm {E : Mask n} : (perms E ∅).card = 0 ↔ ∀ p : Perm n, ¬ good E ∅ p := by
  simp [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem, memp]

theorem onePerm {E X : Mask n} : (perms E X).card = 1 ↔ ∃! p, good E X p := by
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨p,h⟩
    exact ⟨p, memp.mp (h ▸ Finset.mem_singleton_self _), fun q hq => by
      have := memp.mpr hq
      simpa [h] using this⟩
  · rintro ⟨p,h,hu⟩
    exact ⟨p, by ext q; simp only [memp, Finset.mem_singleton]; exact ⟨hu q, fun e => e ▸ h⟩⟩

theorem forced {E : Mask n} (h0 : (perms E ∅).card = 0) {a : V n × V n}
    {p : Perm n} (hp : good E {a} p) : p a.1 = a.2 ∧ a ∉ E := by
  have hx : ∃ i, (i,p i) ∉ E := by
    by_contra! h
    exact noPerm.mp h0 p (by simpa [good] using h)
  obtain ⟨i,hi⟩ := hx
  have eq := Finset.mem_singleton.mp ((Finset.mem_union.mp (hp i)).resolve_left hi)
  obtain rfl := eq.symm
  exact ⟨rfl, hi⟩

theorem monoGood {E X Y : Mask n} {p : Perm n} (h : X ⊆ Y) (hp : good E X p) :
    good E Y p := fun i => Finset.union_subset_union_right h (hp i)

theorem counted {E X : Mask n} (h0 : (perms E ∅).card = 0)
    (h1 : ∀ a ∈ X, (perms E {a}).card = 1) :
    (perms E X).card = X.card ↔ ∀ p, good E X p → ∃ a ∈ X, good E {a} p := by
  classical
  choose f hf hu using fun a : X => (onePerm.mp (h1 a.val a.property))
  let S := X.attach.image f
  have inj : Function.Injective f := by
    intro a b hab
    by_contra hn
    have he := (forced h0 (hf a)).2
    have ha := (forced h0 (hf a)).1
    have hb := hf b a.val.1
    rw [← hab, ha] at hb
    exact hn (Subtype.ext (Finset.mem_singleton.mp ((Finset.mem_union.mp hb).resolve_left he)))
  have hs : S.card = X.card := by simp [S, Finset.card_image_of_injective _ inj]
  have hsub : S ⊆ perms E X := by
    intro p hp
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hp
    exact memp.mpr (monoGood (Finset.singleton_subset_iff.mpr a.property) (hf a))
  constructor
  · intro hc p hp
    have eq := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hm : p ∈ S := eq.symm ▸ memp.mpr hp
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hm
    exact ⟨a,a.property,hf a⟩
  · intro hall
    suffices S = perms E X by rwa [← this]
    apply Finset.Subset.antisymm hsub
    intro p hp
    obtain ⟨a,ha,hsing⟩ := hall p (memp.mp hp)
    exact Finset.mem_image.mpr ⟨⟨a,ha⟩, X.mem_attach _, (hu ⟨a,ha⟩ p hsing).symm⟩

open PEqualNP.CircuitLowerBounds

def W (gs : List Gate) (x : List Bool) : List Bool := Circuit.wires ⟨gs, 0⟩ x

theorem W_nil (x : List Bool) : W [] x = x := rfl

theorem W_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    W (gs ++ [g]) x = W gs x ++ [g.op.eval (g.inputs.map fun i => (W gs x).getD i false)] := by
  simp [W, Circuit.wires, List.foldl_append]

theorem W_length (gs : List Gate) (x : List Bool) : (W gs x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [W_nil]
  | append_singleton gs g ih => rw [W_snoc]; simp [ih]; omega

theorem W_prefix (gs ex : List Gate) (x : List Bool) : ∃ t, W (gs ++ ex) x = W gs x ++ t := by
  induction ex using List.reverseRecOn with
  | nil => exact ⟨[], by simp⟩
  | append_singleton ex g ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t ++ [g.op.eval (g.inputs.map fun i => (W (gs ++ ex) x).getD i false)], ?_⟩
    rw [← List.append_assoc, W_snoc, ht, List.append_assoc]

theorem W_stable (gs ex : List Gate) (x : List Bool) (j : ℕ) (hj : j < x.length + gs.length) :
    (W (gs ++ ex) x).getD j false = (W gs x).getD j false := by
  obtain ⟨t, ht⟩ := W_prefix gs ex x
  rw [ht, List.getD_append _ _ _ _ (by rw [W_length]; exact hj)]

theorem W_input (ex : List Gate) (x : List Bool) (b : ℕ) (hb : b < x.length) :
    (W ex x).getD b false = x.getD b false := by
  simpa [W_nil] using W_stable [] ex x b (by simpa using hb)

theorem top_val (gs : List Gate) (g : Gate) (x : List Bool) :
    (W (gs ++ [g]) x).getD (x.length + gs.length) false =
      g.op.eval (g.inputs.map fun i => (W gs x).getD i false) := by
  rw [W_snoc, List.getD_append_right _ _ _ _ (by rw [W_length])]
  have e0 : x.length + gs.length - (W gs x).length = 0 := by rw [W_length]; omega
  rw [e0, List.getD_cons_zero]

theorem W_append (pre gs : List Gate) (x : List Bool) : W (pre ++ gs) x = W gs (W pre x) := by
  simp [W, Circuit.wires, List.foldl_append]

def OK (N : ℕ) (gs : List Gate) : Prop :=
  ∀ j (h : j < gs.length), (gs[j].op = GateOp.and ∨ gs[j].op = GateOp.or ∨ gs[j].op = GateOp.not) ∧ gs[j].inputs.length ≤ 2 ∧
    ∀ i ∈ gs[j].inputs, i < N + j

theorem OK_nil (N : ℕ) : OK N [] := by
  intro j h
  simp at h

theorem OK_snoc (N : ℕ) (gs : List Gate) (op : GateOp)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (u v : ℕ)
    (hok : OK N gs) (hu : u < N + gs.length) (hv : v < N + gs.length) : OK N (gs ++ [⟨op, [u, v]⟩]) := by
  intro j h
  by_cases hj : j < gs.length
  · rw [List.getElem_append_left hj]
    exact hok j hj
  · have e : j = gs.length := by
      rw [List.length_append, List.length_singleton] at h
      omega
    subst e
    rw [List.getElem_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem_cons_zero]
    refine ⟨hop, by simp, ?_⟩
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact hu
    · exact hv

theorem OK_ops (N : ℕ) (gs : List Gate) (hok : OK N gs) :
    ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧
    g.inputs.length ≤ 2 := by
  intro g hg
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
  exact ⟨(hok j hj).1, (hok j hj).2.1⟩

theorem and_eval (l : List Bool) : GateOp.and.eval l = true ↔ ∀ b ∈ l, b = true := by
  simp [GateOp.eval]

theorem or_eval (l : List Bool) : GateOp.or.eval l = true ↔ ∃ b ∈ l, b = true := by
  simp [GateOp.eval]

theorem eval_step (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (a b : Bool) (r : List Bool) :
    op.eval (op.eval [a, b] :: r) = op.eval (a :: b :: r) := by
  rcases hop with rfl | rfl
  · simp [GateOp.eval, Bool.and_assoc]
  · simp [GateOp.eval, Bool.or_assoc]

theorem chain (N : ℕ) (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) :
    ∀ (l : List ℕ) (gs : List Gate) (w0 : ℕ), OK N gs → w0 < N + gs.length →
      (∀ t ∈ l, t < N + gs.length) →
      ∃ (ext : List Gate) (w : ℕ), OK N (gs ++ ext) ∧ ext.length = l.length ∧ w < N + gs.length + ext.length ∧
        (∀ g ∈ ext, g.op = op) ∧ ∀ x : List Bool, x.length = N →
          (W (gs ++ ext) x).getD w false = op.eval ((w0 :: l).map fun t => (W gs x).getD t false) := by
  intro l
  induction l with
  | nil =>
    intro gs w0 hok hw0 _
    refine ⟨[], w0, by simpa using hok, rfl, by simpa using hw0, by simp, ?_⟩
    intro x _
    rcases hop with rfl | rfl <;> simp [GateOp.eval]
  | cons t l ih =>
    intro gs w0 hok hw0 hl
    have ht : t < N + gs.length := hl t (by simp)
    have hop3 : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not := by
      rcases hop with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    obtain ⟨ext, w, hok', hlen, hw, hex, hv⟩ := ih (gs ++ [⟨op, [w0, t]⟩]) (N + gs.length)
      (OK_snoc N gs op hop3 w0 t hok hw0 ht) (by simp)
      (fun t' ht' => by
        have := hl t' (List.mem_cons_of_mem _ ht')
        rw [List.length_append, List.length_singleton]
        omega)
    have eapp : gs ++ [⟨op, [w0, t]⟩] ++ ext = gs ++ (⟨op, [w0, t]⟩ :: ext) := by simp
    refine ⟨⟨op, [w0, t]⟩ :: ext, w, by rw [← eapp]; exact hok', by simp [hlen], ?_, ?_, ?_⟩
    · rw [List.length_append, List.length_singleton] at hw
      rw [List.length_cons]
      omega
    · intro g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · rfl
      · exact hex g hg
    · intro x hx
      rw [← eapp, hv x hx]
      have htop := top_val gs ⟨op, [w0, t]⟩ x
      rw [hx] at htop
      have hmap : (l.map fun t' => (W (gs ++ [⟨op, [w0, t]⟩]) x).getD t' false) =
          l.map fun t' => (W gs x).getD t' false := by
        apply List.map_congr_left
        intro t' ht'
        exact W_stable gs _ x t' (by rw [hx]; exact hl t' (List.mem_cons_of_mem _ ht'))
      rw [List.map_cons, htop, hmap]
      simp only [List.map_cons, List.map_nil]
      exact eval_step op hop _ _ _

theorem multi (N : ℕ) (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) {ι : Type} [DecidableEq ι]
    (L : ι → List ℕ) : ∀ (T : Finset ι) (gs : List Gate) (c0 : ℕ), OK N gs → c0 < N + gs.length →
      (∀ a ∈ T, ∀ t ∈ L a, t < N + gs.length) →
      ∃ (ext : List Gate) (wire : ι → ℕ), OK N (gs ++ ext) ∧ ext.length = ∑ a ∈ T, (L a).length ∧
        (∀ g ∈ ext, g.op = op) ∧ ∀ a ∈ T, wire a < N + gs.length + ext.length ∧ ∀ x : List Bool, x.length = N →
          (W (gs ++ ext) x).getD (wire a) false = op.eval ((c0 :: L a).map fun t => (W gs x).getD t false) := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro gs c0 hok _ _
    exact ⟨[], fun _ => 0, by simpa using hok, by simp, by simp, by simp⟩
  | insert a T ha ih =>
    intro gs c0 hok hc hL
    obtain ⟨ext, wire, hok1, hlen1, hex1, hw1⟩ := ih gs c0 hok hc
      (fun a' ha' => hL a' (Finset.mem_insert_of_mem ha'))
    obtain ⟨ext2, w, hok2, hlen2, hw, hex2, hv⟩ := chain N op hop (L a) (gs ++ ext) c0 hok1
      (by rw [List.length_append]; omega)
      (fun t ht => by
        have := hL a (Finset.mem_insert_self a T) t ht
        rw [List.length_append]
        omega)
    refine ⟨ext ++ ext2, Function.update wire a w, by rw [← List.append_assoc]; exact hok2, ?_, ?_, ?_⟩
    · rw [Finset.sum_insert ha, List.length_append, hlen1, hlen2]
      omega
    · intro g hg
      rcases List.mem_append.mp hg with h | h
      · exact hex1 g h
      · exact hex2 g h
    · intro a' ha'
      by_cases e : a' = a
      · subst e
        rw [Function.update_self]
        refine ⟨by rw [List.length_append] at hw ⊢; omega, ?_⟩
        intro x hx
        rw [← List.append_assoc, hv x hx]
        congr 1
        apply List.map_congr_left
        intro t ht
        refine W_stable gs ext x t ?_
        rw [hx]
        rcases List.mem_cons.mp ht with rfl | ht
        · exact hc
        · exact hL a' (Finset.mem_insert_self a' T) t ht
      · rw [Function.update_of_ne e]
        obtain ⟨hb, hv'⟩ := hw1 a' (Finset.mem_of_mem_insert_of_ne ha' e)
        refine ⟨by rw [List.length_append]; omega, ?_⟩
        intro x hx
        rw [← List.append_assoc, W_stable (gs ++ ext) ext2 x (wire a') (by
          rw [hx, List.length_append]
          omega), hv' x hx]

theorem wmono : ∀ gs : List Gate, (∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) →
    ∀ x y : List Bool, x.length = y.length → (∀ t, x.getD t false = true → y.getD t false = true) →
    ∀ t, (W gs x).getD t false = true → (W gs y).getD t false = true := by
  intro gs
  induction gs using List.reverseRecOn with
  | nil =>
    intro _ x y _ hxy t
    simpa [W_nil] using hxy t
  | append_singleton gs g ih =>
    intro hops x y hlen hxy t
    have ih' := ih (fun g' hg' => hops g' (List.mem_append_left _ hg')) x y hlen hxy
    have hl : (W gs x).length = (W gs y).length := by rw [W_length, W_length, hlen]
    rw [W_snoc, W_snoc]
    by_cases ht : t < (W gs x).length
    · rw [List.getD_append _ _ _ _ ht, List.getD_append _ _ _ _ (hl ▸ ht)]
      exact ih' t
    · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega), hl]
      by_cases h0 : t - (W gs y).length = 0
      · rw [h0, List.getD_cons_zero, List.getD_cons_zero]
        rcases hops g (by simp) with hg | hg
        · rw [hg, and_eval, and_eval]
          intro h b hb
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
          exact ih' i (h _ (List.mem_map.mpr ⟨i, hi, rfl⟩))
        · rw [hg, or_eval, or_eval]
          rintro ⟨b, hb, hbt⟩
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
          exact ⟨_, List.mem_map.mpr ⟨i, hi, rfl⟩, ih' i hbt⟩
      · obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero h0
        rw [hd]
        simp

theorem ncApp (G T : List Gate) (a b c : ℕ) : PEqualNP.NotBracket.notCount ⟨G ++ T, a⟩ =
    PEqualNP.NotBracket.notCount ⟨G, b⟩ + PEqualNP.NotBracket.notCount ⟨T, c⟩ := by
  simp [PEqualNP.NotBracket.notCount, List.filter_append]

theorem ncOneNot (g : Gate) (a : ℕ) (h : g.op = GateOp.not) :
    PEqualNP.NotBracket.notCount ⟨[g], a⟩ = 1 := by
  simp [PEqualNP.NotBracket.notCount, h]

theorem ncOneOther (g : Gate) (a : ℕ) (h : g.op ≠ GateOp.not) :
    PEqualNP.NotBracket.notCount ⟨[g], a⟩ = 0 := by
  simp [PEqualNP.NotBracket.notCount, h]

theorem nc_zero (gs : List Gate) (a : ℕ) (h : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) :
    PEqualNP.NotBracket.notCount ⟨gs, a⟩ = 0 := by
  induction gs with
  | nil => simp [PEqualNP.NotBracket.notCount]
  | cons g gs ih =>
    have e := ncApp [g] gs a a a
    rw [List.singleton_append] at e
    rw [e, ih (fun g' hg' => h g' (List.mem_cons_of_mem _ hg')),
      ncOneOther g a (by rcases h g (by simp) with h' | h' <;> simp [h'])]


abbrev Pin (n : Nat) := Bool × Fin n × Fin n × Fin 3
def phase (pivot step : Fin n) : Fin 3 := if step < pivot then 0 else if step = pivot then 1 else 2
def pivot (p : Perm n) (r : Bool × Fin n) := if r.1 then p.symm r.2 else p r.2
def uses (p : Perm n) (a : Pin n) := a.2.2.2 = phase (pivot p (a.1,a.2.1)) a.2.2.1
def input {m : Nat} (idx : Fin m ≃ Pin n) (on : Finset (Pin n)) :=
  List.ofFn (fun i => decide (idx i ∈ on)) ++ [false,true]

noncomputable def legal (E T : Mask n) (on : Finset (Pin n)) := by
  classical
  exact Finset.univ.filter (fun p : Perm n => good E T p ∧ ∀ a, uses p a → a ∈ on)

theorem leg {E T : Mask n} {on : Finset (Pin n)} {p : Perm n} :
    p ∈ legal E T on ↔ good E T p ∧ ∀ a, uses p a → a ∈ on := by classical simp [legal]

theorem tags (s : Fin n) {E T : Mask n} (hc : ∀ X ⊆ T, (perms E X).card = X.card) :
    ∃ tag : Perm n → Pin n, ∀ p ∈ perms E T, ∀ q ∈ perms E T, uses q (tag p) ↔ q = p := by
  classical
  have h0 : (perms E ∅).card = 0 := hc ∅ (Finset.empty_subset _)
  have h1 : ∀ a ∈ T, (perms E {a}).card = 1 := fun a ha => by
    simpa using hc {a} (Finset.singleton_subset_iff.mpr ha)
  have cov := (counted h0 h1).mp (hc T (Finset.Subset.refl _))
  choose edge hm hw using fun p : perms E T => cov p (memp.mp p.property)
  let tag (p : Perm n) : Pin n := if h : p ∈ perms E T then
    (false,(edge ⟨p,h⟩).1,(edge ⟨p,h⟩).2,1) else (false,s,s,1)
  refine ⟨tag,?_⟩
  intro p hp q hq
  let a := edge ⟨p,hp⟩
  let b := edge ⟨q,hq⟩
  have hpa := forced h0 (hw ⟨p,hp⟩)
  have eq : uses q (tag p) ↔ q a.1 = a.2 := by
    simp only [tag,dite_eq_left hp,uses,pivot,Bool.false_eq_true,ite_false]
    change (1 : Fin 3) = phase (q a.1) a.2 ↔ _
    unfold phase
    split_ifs <;> grind
  rw [eq]
  refine ⟨fun he => ?_,fun he => he ▸ hpa.1⟩
  have hh := hw ⟨q,hq⟩ a.1
  rw [he] at hh
  have hab : a = b := Finset.mem_singleton.mp ((Finset.mem_union.mp hh).resolve_left hpa.2)
  obtain ⟨z,_,hz⟩ := onePerm.mp (h1 a (hm ⟨p,hp⟩))
  exact (hz q (hab ▸ hw ⟨q,hq⟩)).trans (hz p (hw ⟨p,hp⟩)).symm

def inc (x y : List Bool) := ∀ i, x.getD i false = true → y.getD i false = true

theorem appendInc {x y : List Bool} (hl : x.length = y.length) (h : inc x y) {b c : Bool}
    (hb : b = true → c = true) : inc (x++[b]) (y++[c]) := by
  intro i
  by_cases hi : i < x.length
  · simpa only [List.getD_append _ _ _ _ hi,List.getD_append _ _ _ _ (hl ▸ hi)] using h i
  rw [List.getD_append_right _ _ _ _ (by omega),List.getD_append_right _ _ _ _ (by omega),hl]
  cases i-y.length with
  | zero => exact hb
  | succ j => simp

def nextBit (g : Gate) (x : List Bool) := g.op.eval (g.inputs.map (fun i => x.getD i false))

theorem notAnti {g : Gate} (hg : g.op = GateOp.not) {x y : List Bool} (hi : inc x y)
    (h : nextBit g y = true) : nextBit g x = true := by
  unfold nextBit at *
  rw [hg] at *
  cases he : g.inputs with
  | nil => simp [GateOp.eval]
  | cons i l =>
    simp [he,GateOp.eval] at h ⊢
    cases hx : x.getD i false
    · simpa [List.getD] using hx
    · have := hi i hx
      simp_all

theorem ranks (gs : List Gate) (hop : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) :
    ∃ rank : List Bool → Nat, (∀ x, rank x < 2^PEqualNP.NotBracket.notCount ⟨gs,0⟩) ∧
      ∀ x y, x.length = y.length → inc x y → rank x ≤ rank y ∧
        (rank x = rank y → inc (W gs x) (W gs y)) := by
  induction gs using List.reverseRecOn with
  | nil => exact ⟨fun _ => 0,fun _ => by change 0 < 1; omega,fun _ _ _ h => ⟨le_rfl,fun _ => h⟩⟩
  | append_singleton gs g ih =>
    obtain ⟨r,hr,hm⟩ := ih (fun t ht => hop t (List.mem_append_left _ ht))
    have hnc := ncApp gs [g] 0 0 0
    by_cases hg : g.op = GateOp.not
    · rw [ncOneNot g 0 hg] at hnc
      let bit := fun x => nextBit g (W gs x)
      let f := fun x => 2*r x + if bit x then 0 else 1
      refine ⟨f,fun x => ?_,fun x y hl hi => ?_⟩
      · rw [hnc,pow_succ]
        have := hr x
        dsimp only [f]
        split <;> omega
      · obtain ⟨hle,he⟩ := hm x y hl hi
        by_cases eq : r x = r y
        · have hxy := he eq
          have ant : bit y = true → bit x = true := notAnti hg hxy
          refine ⟨?_,?_⟩
          · cases hx : bit x <;> cases hy : bit y <;> simp_all [f]
          · intro e
            have bits : bit x = bit y := by
              cases hx : bit x <;> cases hy : bit y <;> simp_all [f]
            rw [W_snoc,W_snoc]
            exact appendInc (by rw [W_length,W_length,hl]) hxy (fun h => bits.symm.trans h)
        · have lt : f x < f y := by dsimp only [f]; split <;> split <;> omega
          exact ⟨lt.le,fun e => (lt.ne e).elim⟩
    · rw [ncOneOther g 0 hg,Nat.add_zero] at hnc
      have hg' : g.op = GateOp.and ∨ g.op = GateOp.or := by rcases hop g (by simp) with h|h|h <;> tauto
      refine ⟨r,fun x => hnc ▸ hr x,?_⟩
      intro x y hl hi
      obtain ⟨h1,h2⟩ := hm x y hl hi
      refine ⟨h1,fun e => ?_⟩
      rw [W_append,W_append]
      exact wmono [g] (by simpa) _ _ (by rw [W_length,W_length,hl]) (h2 e)

theorem input_get {m : Nat} (idx : Fin m ≃ Pin n) (x : Finset (Pin n)) (t : Fin m) :
    (input idx x).getD t.val false = decide (idx t ∈ x) := by
  unfold input
  rw [List.getD_append _ _ _ _ (by simp),List.getD_eq_getElem _ _ (by simp)]
  simp

theorem input_inc {m : Nat} (idx : Fin m ≃ Pin n) {a b : Finset (Pin n)} (h : a ⊆ b) :
    inc (input idx a) (input idx b) := by
  intro t
  by_cases ht : t < m
  · rw [input_get idx a ⟨t,ht⟩,input_get idx b ⟨t,ht⟩]
    simpa only [decide_eq_true_eq] using @h (idx ⟨t,ht⟩)
  · unfold input
    rw [List.getD_append_right _ _ _ _ (by simp; omega),List.getD_append_right _ _ _ _ (by simp; omega)]
    simp only [List.length_ofFn]
    exact id

theorem shrink {α : Type} [DecidableEq α] (P : Finset α) (w N : Nat) (r : Finset α → Nat)
    (hr : ∀ S ⊆ P, r S < N)
    (hs : ∀ S ⊆ P, ∃ V ⊆ S, V.card ≤ w ∧ ((S \ V).Nonempty → r (S \ V) < r S)) :
    P.card ≤ w*N := by
  have bound : ∀ t, ∀ S ⊆ P, r S < t → S.card ≤ w*t := by
    intro t
    induction t with
    | zero => omega
    | succ t ih =>
      intro S hS h
      obtain ⟨V,hVS,hc,hlt⟩ := hs S hS
      have eq := Finset.card_sdiff_add_card_eq_card hVS
      rw [Nat.mul_succ]
      by_cases hne : (S \ V).Nonempty
      · have := ih (S \ V) (Finset.Subset.trans Finset.sdiff_subset hS) (by have := hlt hne; omega)
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne,Finset.card_empty] at eq
        omega
  exact bound N P (Finset.Subset.refl _) (hr P (Finset.Subset.refl _))

noncomputable def Works {m : Nat} (idx : Fin m ≃ Pin n) (E T : Mask n) (w r : Nat) (C : Circuit) :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (m+2) C ∧
  C.output < m+2+C.size ∧ PEqualNP.NotBracket.notCount C ≤ r ∧
  ∃ tap : Pin n → Bool → Fin (m+2+C.size), ∀ on : Finset (Pin n),
    (C.eval (input idx on) = true ↔ (legal E T on).Nonempty) ∧
    ∃ V : Finset (Perm n), V ⊆ legal E T on ∧ V.card ≤ w ∧ (V.Nonempty ↔ (legal E T on).Nonempty) ∧
      ∀ a b, ((C.wires (input idx on)).getD (tap a b).val false = true ↔
        ∃ p ∈ V, decide (uses p a) = b)

theorem lower {m w r : Nat} (s : Fin n) (idx : Fin m ≃ Pin n) {E T : Mask n}
    (hc : ∀ X ⊆ T, (perms E X).card = X.card) {C : Circuit} (hw : Works idx E T w r C) :
    T.card ≤ w*2^r := by
  classical
  obtain ⟨hf,_,_,nc,tap,rep⟩ := hw
  obtain ⟨rank,hr,incR⟩ := ranks C.gates (fun g hg => by
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using (hf g hg).1)
  obtain ⟨tag,privatePin⟩ := tags s hc
  let P := perms E T
  let on := fun S : Finset (Perm n) => S.biUnion (fun p => Finset.univ.filter (uses p))
  have eq (S : Finset (Perm n)) (sub : S ⊆ P) : legal E T (on S) = S := by
    ext p
    rw [leg]
    constructor
    · rintro ⟨hp,h⟩
      have hp' := memp.mpr hp
      obtain ⟨q,hq,ht⟩ := Finset.mem_biUnion.mp (h (tag p) ((privatePin p hp' p hp').mpr rfl))
      exact (privatePin p hp' q (sub hq)).mp (Finset.mem_filter.mp ht).2 ▸ hq
    · intro hp
      exact ⟨memp.mp (sub hp),fun a ha => Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩⟩⟩
  let wire S := input idx (on S)
  have hlen S : (wire S).length = m+2 := by simp [wire,input]
  have data S (sub : S ⊆ P) := (rep (on S)).2
  rw [← hc T (Finset.Subset.refl _)]
  apply shrink P w (2^r) (fun S => rank (wire S))
  · intro S _
    exact (hr _).trans_le (Nat.pow_le_pow_right (by decide) nc)
  · intro S hS
    obtain ⟨V,hV,small,_,ht⟩ := data S hS
    rw [eq S hS] at hV
    refine ⟨V,hV,small,?_⟩
    let U := S \ V
    have us : U ⊆ S := Finset.sdiff_subset
    intro hne
    obtain ⟨V',hV',_,ne,ht'⟩ := data U (us.trans hS)
    rw [eq U (us.trans hS)] at hV' ne
    obtain ⟨p,hp⟩ := ne.mpr hne
    have hpP := hS (us (hV' hp))
    have hib : inc (wire U) (wire S) := input_inc idx (Finset.biUnion_subset_biUnion_of_subset_left _ us)
    obtain ⟨hle,hm⟩ := incR _ _ ((hlen U).trans (hlen S).symm) hib
    apply lt_of_le_of_ne hle
    intro he
    have hit := (ht' (tag p) true).mpr ⟨p,hp,decide_eq_true ((privatePin _ hpP _ hpP).mpr rfl)⟩
    obtain ⟨q,hq,hused⟩ := (ht (tag p) true).mp (hm he _ hit)
    have eqp := (privatePin p hpP q (hS (hV hq))).mp (of_decide_eq_true hused)
    exact (Finset.mem_sdiff.mp (hV' hp)).2 (eqp ▸ hq)

variable {m : Nat}

def Signal (idx : Fin m ≃ Pin n) (g : List Gate) (f : Finset (Pin n) → Prop) :=
  ∃ t, t < m+2+g.length ∧ ∀ x, (W g (input idx x)).getD t false = true ↔ f x

def Extension (m : Nat) (g h : List Gate) (c r : Nat) :=
  ∃ e, h = g++e ∧ OK (m+2) h ∧ e.length ≤ c ∧ PEqualNP.NotBracket.notCount ⟨e,0⟩ ≤ r

theorem Extension.ok {g h : List Gate} {c r : Nat} (e : Extension m g h c r) : OK (m+2) h := by
  obtain ⟨_,_,h,_⟩ := e
  exact h

theorem Extension.weaken {g h : List Gate} {c r c' r' : Nat} (e : Extension m g h c r)
    (hc : c ≤ c') (hr : r ≤ r') : Extension m g h c' r' := by
  obtain ⟨t,eq,ok,hc',hr'⟩ := e
  exact ⟨t,eq,ok,hc'.trans hc,hr'.trans hr⟩

theorem Extension.thenDo {g h t : List Gate} {a b c d : Nat}
    (e : Extension m g h a b) (e' : Extension m h t c d) : Extension m g t (a+c) (b+d) := by
  obtain ⟨s,rfl,_,hs,hn⟩ := e
  obtain ⟨l,rfl,ok,hl,hn'⟩ := e'
  exact ⟨s++l,List.append_assoc _ _ _,ok,by rw [List.length_append]; omega,
    by rw [ncApp s l 0 0 0]; omega⟩

theorem Extension.stay {g : List Gate} (h : OK (m+2) g) : Extension m g g 0 0 :=
  ⟨[],by simp,h,by simp,by decide⟩

theorem Extension.keep {g h : List Gate} {c r : Nat} (e : Extension m g h c r)
    {idx : Fin m ≃ Pin n} {f} (s : Signal idx g f) : Signal idx h f := by
  obtain ⟨t,rfl,_,_,_⟩ := e
  obtain ⟨w,hw,hv⟩ := s
  exact ⟨w,by simp; omega, fun x => by
    rw [W_stable _ _ _ _ (by simpa [input] using hw)]
    exact hv x⟩

theorem Signal.congr {idx : Fin m ≃ Pin n} {g f f'} (s : Signal idx g f)
    (he : ∀ x, f x ↔ f' x) : Signal idx g f' := by
  obtain ⟨w,hw,hv⟩ := s
  exact ⟨w,hw,fun x => (hv x).trans (he x)⟩

theorem constSig (idx : Fin m ≃ Pin n) (g : List Gate) (b : Bool) : Signal idx g (fun _ => b = true) := by
  let j := if b then m+1 else m
  refine ⟨j,by dsimp [j]; split <;> omega,?_⟩
  intro x
  rw [W_input _ _ _ (by cases b <;> simp [input,j])]
  cases b <;> simp only [j,Bool.false_eq_true,ite_false,ite_true]
  all_goals
    unfold input
    rw [List.getD_append_right _ _ _ _ (by simp)]
    simp

theorem inputSig (idx : Fin m ≃ Pin n) (g : List Gate) (a : Pin n) : Signal idx g (fun x => a ∈ x) := by
  let i := idx.symm a
  refine ⟨i.val,by have := i.isLt; omega,?_⟩
  intro x
  rw [W_input _ _ _ (by simp [input]; have := i.isLt; omega),input_get]
  simp [i]

def agg {J : Type} (b : Bool) (S : Finset J) (f : J → Prop) :=
  if b then ∀ j ∈ S, f j else ∃ j ∈ S, f j

theorem aggregate {I J : Type} [Fintype I] [DecidableEq J]
    {idx : Fin m ≃ Pin n} {g : List Gate} (ok : OK (m+2) g)
    (b : Bool) (S : I → Finset J) (f : I → J → Finset (Pin n) → Prop)
    (hs : ∀ i j, j ∈ S i → Signal idx g (f i j)) :
    ∃ h, Extension m g h (∑ i, (S i).card) 0 ∧
      ∀ i, Signal idx h (fun x => agg b (S i) (fun j => f i j x)) := by
  classical
  let wire (i : I) (j : J) := if h : j ∈ S i then (hs i j h).choose else 0
  have spec (i : I) (j : J) (hj : j ∈ S i) : wire i j < m+2+g.length ∧
      ∀ x, (W g (input idx x)).getD (wire i j) false = true ↔ f i j x := by
    simpa only [wire,dite_eq_left hj] using (hs i j hj).choose_spec
  obtain ⟨w,hw,hv⟩ := constSig idx g b
  let op := if b then GateOp.and else GateOp.or
  let l (i : I) := (S i).toList.map (wire i)
  obtain ⟨e,t,ok',len,ops,sem⟩ := multi (m+2) op (by cases b <;> simp [op]) l Finset.univ g w ok hw (by
    intro i _ v ha
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
    exact (spec i j (Finset.mem_toList.mp hj)).1)
  refine ⟨g++e,⟨e,rfl,ok',by simp [l] at len; omega,?_⟩,fun i => ⟨t i,?_,?_⟩⟩
  · rw [nc_zero _ _ (fun t ht => by rw [ops t ht]; cases b <;> simp [op])]
  · have := (sem i (Finset.mem_univ _)).1
    rw [List.length_append]
    omega
  · intro x
    rw [(sem i (Finset.mem_univ _)).2 _ (by simp [input])]
    cases b
    · simp only [op,Bool.false_eq_true,ite_false,or_eval,List.map_cons,List.mem_cons,agg]
      have hn := hv x
      simp only [Bool.false_eq_true,iff_false] at hn
      constructor
      · rintro ⟨v,(rfl|hv'),ht⟩
        · exact (hn ht).elim
        · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv'
          obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
          exact ⟨j,Finset.mem_toList.mp hj,(spec i j (Finset.mem_toList.mp hj)).2 x |>.mp ht⟩
      · rintro ⟨j,hj,hj'⟩
        exact ⟨_,Or.inr (List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨j,Finset.mem_toList.mpr hj,rfl⟩,rfl⟩),
          ((spec i j hj).2 x).mpr hj'⟩
    · simp only [op,ite_true,and_eval,List.map_cons,List.mem_cons,agg]
      constructor
      · intro h j hj
        exact ((spec i j hj).2 x).mp (h _ (Or.inr (List.mem_map.mpr
          ⟨_,List.mem_map.mpr ⟨j,Finset.mem_toList.mpr hj,rfl⟩,rfl⟩)))
      · intro h v hv'
        rcases hv' with rfl|hv'
        · exact (hv x).mpr rfl
        · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv'
          obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
          exact ((spec i j (Finset.mem_toList.mp hj)).2 x).mpr (h _ (Finset.mem_toList.mp hj))

def joinP (b : Bool) (f q : Prop) := if b then f ∧ q else f ∨ q

theorem pairs {I : Type} [Fintype I] {idx : Fin m ≃ Pin n} {g : List Gate} (ok : OK (m+2) g)
    (b : Bool) {f q : I → Finset (Pin n) → Prop}
    (hf : ∀ i, Signal idx g (f i)) (hq : ∀ i, Signal idx g (q i)) :
    ∃ h, Extension m g h (2*Fintype.card I) 0 ∧
      ∀ i, Signal idx h (fun x => joinP b (f i x) (q i x)) := by
  obtain ⟨h,e,hs⟩ := aggregate (idx := idx) ok b (fun _ : I => (Finset.univ : Finset Bool))
    (fun i t => if t then f i else q i) (fun i t _ => by cases t; exacts [hq i,hf i])
  refine ⟨h,by simpa [Nat.mul_comm] using e,fun i => (hs i).congr (fun x => ?_)⟩
  cases b <;> simp [agg,joinP,Bool.forall_bool,Bool.exists_bool,and_comm,or_comm]

theorem negate {idx : Fin m ≃ Pin n} {g : List Gate} (ok : OK (m+2) g)
    {f} (hf : Signal idx g f) : ∃ h, Extension m g h 1 1 ∧ Signal idx h (fun x => ¬ f x) := by
  obtain ⟨w,hw,hv⟩ := hf
  let gate : Gate := ⟨GateOp.not,[w,w]⟩
  refine ⟨g++[gate],⟨[gate],rfl,OK_snoc _ _ _ (Or.inr (Or.inr rfl)) _ _ ok hw hw,by simp,
    by rw [ncOneNot gate 0 rfl]⟩,m+2+g.length,by simp,?_⟩
  intro x
  have e := top_val g gate (input idx x)
  have len : (input idx x).length = m+2 := by simp [input]
  rw [len] at e
  change _ ↔ ¬ f x
  rw [← hv x,e]
  simp [gate,GateOp.eval]

def prior {d : Nat} (t : Nat) := Finset.univ.filter (fun j : Fin d => j.val < t)

theorem scan {I : Type} [Fintype I] {d : Nat} {idx : Fin m ≃ Pin n} {g : List Gate}
    (ok : OK (m+2) g) (b : Bool) {f : I → Fin d → Finset (Pin n) → Prop}
    (hf : ∀ i j, Signal idx g (f i j)) (t : Nat) (ht : t ≤ d) :
    ∃ h, Extension m g h (2*Fintype.card I*t) 0 ∧ ∀ i a, a ≤ t →
      Signal idx h (fun x => agg b (prior a) (fun j => f i j x)) := by
  classical
  induction t with
  | zero =>
    refine ⟨g,(Extension.stay ok).weaken (by simp) le_rfl,fun i a ha => ?_⟩
    have e : a = 0 := by omega
    exact (constSig idx g b).congr (fun x => by cases b <;> simp [e,agg,prior])
  | succ t ih =>
    obtain ⟨h,e,hs⟩ := ih (by omega)
    let j : Fin d := ⟨t,by omega⟩
    obtain ⟨h',e',hs'⟩ := pairs e.ok b (fun i => hs i t le_rfl) (fun i => e.keep (hf i j))
    refine ⟨h',(e.thenDo e').weaken (by rw [Nat.mul_succ]) (by simp),?_⟩
    intro i a ha
    by_cases hle : a ≤ t
    · exact e'.keep (hs i a hle)
    have eq : prior a = insert j (prior t) := by
      ext z
      simp only [prior,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
      have eqv : z = j ↔ z.val = t := Fin.ext_iff
      omega
    apply (hs' i).congr
    intro x
    cases b <;> simp only [joinP,agg,eq,ite_true,Bool.false_eq_true,ite_false,Finset.mem_insert] <;> grind

theorem scans {I : Type} [Fintype I] {d : Nat} {idx : Fin m ≃ Pin n} {g : List Gate}
    (ok : OK (m+2) g) (b : Bool) {f q : I → Fin d → Finset (Pin n) → Prop}
    (hf : ∀ i j, Signal idx g (f i j)) (hq : ∀ i j, Signal idx g (q i j)) :
    ∃ h, Extension m g h (4*Fintype.card I*d) 0 ∧
      (∀ i (t : Fin d), Signal idx h (fun x => if b then ∀ j < t, f i j x else ∃ j < t, f i j x)) ∧
      (∀ i (t : Fin d), Signal idx h (fun x => if b then ∀ j > t, q i j x else ∃ j > t, q i j x)) := by
  obtain ⟨h,e,hs⟩ := scan ok b hf d le_rfl
  obtain ⟨h',e',hs'⟩ := scan e.ok b (fun i (j : Fin d) => e.keep (hq i j.rev)) d le_rfl
  refine ⟨h',(e.thenDo e').weaken (by ring_nf; omega) (by simp),?_,?_⟩
  · intro i t
    apply (e'.keep (hs i t.val t.isLt.le)).congr
    intro x
    cases b <;> simp only [agg,prior,ite_true,Bool.false_eq_true,ite_false,Finset.mem_filter,Finset.mem_univ,true_and] <;> rfl
  · intro i t
    apply (hs' i t.rev.val t.rev.isLt.le).congr
    intro x
    have eq (j : Fin d) : j.val < t.rev.val ↔ t < j.rev := by
      change j < t.rev ↔ t < j.rev
      rw [← Fin.rev_lt_rev,Fin.rev_rev]
    cases b
    · simp only [agg,Bool.false_eq_true,ite_false,prior,Finset.mem_filter,Finset.mem_univ,true_and,eq]
      exact ⟨fun ⟨j,hj,hq⟩ => ⟨j.rev,hj,hq⟩,fun ⟨j,hj,hq⟩ => ⟨j.rev,by simpa,by simpa⟩⟩
    · simp only [agg,ite_true,prior,Finset.mem_filter,Finset.mem_univ,true_and,eq]
      exact ⟨fun H j hj => by simpa using H j.rev (by simpa),fun H j hj => H j.rev hj⟩

abbrev Row (n : Nat) := Bool × Fin n
abbrev Cell (n : Nat) := Row n × Fin n
def pin (r : Row n) (j : Fin n) (v : Fin 3) : Pin n := (r.1,r.2,j,v)
def allowed (z : Cell n) (x : Finset (Pin n)) := ∀ j, pin z.1 j (phase z.2 j) ∈ x

theorem allowCircuit (idx : Fin m ≃ Pin n) :
    ∃ g, Extension m [] g (16*n*n) 0 ∧ ∀ z, Signal idx g (allowed z) := by
  obtain ⟨g,e,lo,hi⟩ := scans (OK_nil (m+2)) true
    (fun r j => inputSig idx [] (pin r j 0)) (fun r j => inputSig idx [] (pin r j 2))
  obtain ⟨h,e',and1⟩ := pairs e.ok true (fun z : Cell n => lo z.1 z.2) (fun z => hi z.1 z.2)
  obtain ⟨h',e'',and2⟩ := pairs e'.ok true and1 (fun z => inputSig idx h (pin z.1 z.2 1))
  refine ⟨h',((e.thenDo e').thenDo e'').weaken (by simp [Row,Cell]; ring_nf; omega) (by simp),?_⟩
  intro z
  apply (and2 z).congr
  intro x
  simp only [joinP,ite_true,allowed]
  constructor
  · rintro ⟨⟨hl,hr⟩,he⟩ j
    rcases lt_trichotomy j z.2 with hj|rfl|hj
    · simpa [phase,hj] using hl j hj
    · simpa [phase] using he
    · simpa [phase,hj.not_gt,hj.ne'] using hr j hj
  · intro h
    exact ⟨⟨fun j hj => by simpa [phase,hj] using h j,
      fun j hj => by simpa [phase,hj.not_gt,hj.ne'] using h j⟩,by simpa [phase] using h z.2⟩

def seen {P : Type} (pv : P → Row n → Fin n) (sel : P → Finset (Pin n) → Prop)
    (z : Cell n) (x : Finset (Pin n)) := ∃ p, sel p x ∧ pv p z.1 = z.2

theorem reportCircuit {idx : Fin m ≃ Pin n} {g : List Gate} (ok : OK (m+2) g)
    {P : Type} (pv : P → Row n → Fin n) (sel : P → Finset (Pin n) → Prop)
    (hseen : ∀ z, Signal idx g (seen pv sel z)) :
    ∃ h, Extension m g h (48*n*n) 0 ∧ ∀ a : Pin n, ∀ b : Bool, Signal idx h (fun x =>
      ∃ p, sel p x ∧ decide (a.2.2.2 = phase (pv p (a.1,a.2.1)) a.2.2.1) = b) := by
  classical
  obtain ⟨h,e,lo,hi⟩ := scans ok false (fun r j => hseen (r,j)) (fun r j => hseen (r,j))
  let cand (a : Pin n) (t : Fin 3) (x : Finset (Pin n)) := ∃ p, sel p x ∧
    phase (pv p (a.1,a.2.1)) a.2.2.1 = t
  have hc (a : Pin n) (t : Fin 3) : Signal idx h (cand a t) := by
    rcases a with ⟨b,i,j,v⟩
    fin_cases t
    · apply (hi (b,i) j).congr
      intro x
      simp only [ite_false,Bool.false_eq_true,seen,cand]
      constructor
      · rintro ⟨k,hk,p,hp,rfl⟩
        exact ⟨p,hp,by simp [phase,hk]⟩
      · rintro ⟨p,hp,he⟩
        refine ⟨_,?_,p,hp,rfl⟩
        unfold phase at he
        split_ifs at he <;> grind
    · apply (e.keep (hseen ((b,i),j))).congr
      intro x
      simp only [seen,cand]
      constructor
      · rintro ⟨p,hp,he⟩
        exact ⟨p,hp,by simp [phase,he]⟩
      · rintro ⟨p,hp,he⟩
        refine ⟨p,hp,?_⟩
        unfold phase at he
        split_ifs at he <;> grind
    · apply (lo (b,i) j).congr
      intro x
      simp only [ite_false,Bool.false_eq_true,seen,cand]
      constructor
      · rintro ⟨k,hk,p,hp,rfl⟩
        exact ⟨p,hp,by simp [phase,hk.not_gt,hk.ne']⟩
      · rintro ⟨p,hp,he⟩
        refine ⟨_,?_,p,hp,rfl⟩
        unfold phase at he
        split_ifs at he <;> grind
  let S (y : Pin n × Bool) := Finset.univ.filter (fun t : Fin 3 => decide (y.1.2.2.2 = t) = y.2)
  obtain ⟨h',e',sigs⟩ := aggregate e.ok false S (fun y => cand y.1) (fun y j _ => hc y.1 j)
  have cost : ∑ y, (S y).card ≤ Fintype.card (Pin n × Bool)*3 := by
    simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Pin n × Bool))) (fun y _ => Finset.card_le_univ (S y))
  refine ⟨h',(e.thenDo e').weaken (by simp [Pin,Row] at cost ⊢; nlinarith) (by simp),?_⟩
  intro a b
  apply (sigs (a,b)).congr
  intro x
  simp only [agg,Bool.false_eq_true,ite_false,S,Finset.mem_filter,Finset.mem_univ,true_and,cand]
  exact ⟨fun ⟨t,ht,p,hp,he⟩ => ⟨p,hp,he ▸ ht⟩,fun ⟨p,hp,ht⟩ => ⟨_,ht,p,hp,rfl⟩⟩

abbrev Bits (d : Nat) := Fin d → Bool

theorem priority (d : Nat) {idx : Fin m ≃ Pin n} {g : List Gate} (ok : OK (m+2) g)
    (f : Bits d → Finset (Pin n) → Prop) (hf : ∀ i, Signal idx g (f i)) :
    ∃ (h : List Gate) (sel : Bits d → Finset (Pin n) → Prop), Extension m g h (12*2^d) d ∧
      (∀ i, Signal idx h (sel i)) ∧ (∀ i x, sel i x → f i x) ∧
      (∀ x, (∃ i, f i x) → ∃ i, sel i x) ∧ ∀ i j x, sel i x → sel j x → i = j := by
  classical
  induction d generalizing g with
  | zero =>
    exact ⟨g,f,(Extension.stay ok).weaken (by simp) le_rfl,hf,fun _ _ => id,fun _ => id,fun i j _ _ _ => Subsingleton.elim i j⟩
  | succ d ih =>
    let child (b : Bool) (i : Bits d) : Bits (d+1) := Fin.cons b i
    let tail (j : Bits (d+1)) : Bits d := fun i => j i.succ
    have eta (j : Bits (d+1)) : child (j 0) (tail j) = j := by
      funext i
      refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
    have tl (b : Bool) (i : Bits d) : tail (child b i) = i := rfl
    have hd (b : Bool) (i : Bits d) : child b i 0 = b := rfl
    let parent (i : Bits d) x := f (child false i) x ∨ f (child true i) x
    obtain ⟨g1,e1,bits⟩ := pairs ok false (fun i => hf (child false i)) (fun i => hf (child true i))
    obtain ⟨g2,active,e2,sa,sub,existsA,uniqueA⟩ := ih e1.ok parent bits
    let left (i : Bits d) x := active i x ∧ f (child false i) x
    obtain ⟨g3,e3,sl⟩ := pairs e2.ok true sa (fun i => (e1.thenDo e2).keep (hf (child false i)))
    let useLeft (x : Finset (Pin n)) := ∃ i, left i x
    obtain ⟨g4,e4,haveOr⟩ := aggregate e3.ok false (fun _ : Unit => (Finset.univ : Finset (Bits d)))
      (fun _ => left) (fun _ i _ => sl i)
    have sigL : Signal idx g4 useLeft := (haveOr ()).congr (by simp [useLeft,agg])
    obtain ⟨g5,e5,sn⟩ := negate e4.ok sigL
    let e15 := (((e1.thenDo e2).thenDo e3).thenDo e4).thenDo e5
    let e25 := ((e3.thenDo e4).thenDo e5)
    obtain ⟨g6,e6,sr⟩ := pairs e5.ok true (fun i => e25.keep (sa i)) (fun i => e15.keep (hf (child true i)))
    obtain ⟨g7,e7,sr'⟩ := pairs e6.ok true sr (fun _ => e6.keep sn)
    let choose (j : Bits (d+1)) x := if j 0 then
      (active (tail j) x ∧ f (child true (tail j)) x) ∧ ¬ useLeft x else left (tail j) x
    have selectA (j : Bits (d+1)) x (hj : choose j x) : active (tail j) x := by
      unfold choose at hj
      split at hj
      · exact hj.1.1
      · exact hj.1
    refine ⟨g7,choose,((e15.thenDo e6).thenDo e7).weaken ?_ (by omega),?_,?_,?_,?_⟩
    · simp [Bits,pow_succ]
      have := Nat.two_pow_pos d
      omega
    · intro j
      by_cases hj : j 0 = true
      · simpa only [choose,hj,ite_true,joinP] using sr' (tail j)
      · simpa only [choose,hj,Bool.false_eq_true,ite_false,left,joinP,ite_true] using (((e4.thenDo e5).thenDo e6).thenDo e7).keep (sl (tail j))
    · intro j x hj
      have e := eta j
      cases he : j 0 <;> rw [he] at e
      · rw [← e]; exact (show left (tail j) x by simpa only [choose,he,Bool.false_eq_true,ite_false] using hj).2
      · rw [← e]; exact (show (active (tail j) x ∧ f (child true (tail j)) x) ∧ ¬ useLeft x by simpa only [choose,he,ite_true] using hj).1.2
    · intro x hx
      obtain ⟨j,hj⟩ := hx
      have par : parent (tail j) x := by
        have e := eta j
        cases he : j 0 <;> rw [he] at e
        exacts [Or.inl (e.symm ▸ hj),Or.inr (e.symm ▸ hj)]
      obtain ⟨i,hi⟩ := existsA x ⟨tail j,par⟩
      by_cases existL : useLeft x
      · obtain ⟨l,hl⟩ := existL
        exact ⟨child false l,by simpa only [choose,hd,tl,Bool.false_eq_true,ite_false] using hl⟩
      · have hp := sub i x hi
        have nh : ¬ f (child false i) x := fun hh => existL ⟨i,hi,hh⟩
        exact ⟨child true i,by simpa only [choose,hd,tl,ite_true] using And.intro (And.intro hi (hp.resolve_left nh)) existL⟩
    · intro i j x hi hj
      have e := uniqueA _ _ x (selectA i x hi) (selectA j x hj)
      have head : i 0 = j 0 := by
        cases ei : i 0 <;> cases ej : j 0 <;> try rfl
        · have hL : left (tail i) x := by simpa [choose,ei] using hi
          have hR : ¬ useLeft x := (show _ ∧ ¬ useLeft x by simpa [choose,ej] using hj).2
          exact (hR ⟨_,hL⟩).elim
        · have hL : left (tail j) x := by simpa [choose,ej] using hj
          have hR : ¬ useLeft x := (show _ ∧ ¬ useLeft x by simpa [choose,ei] using hi).2
          exact (hR ⟨_,hL⟩).elim
      exact (eta i).symm.trans ((congrArg₂ child head e).trans (eta j))

noncomputable def chosenSet {P X : Type} [Fintype P] (sel : P → X → Prop) (x : X) : Finset P := by
  classical
  exact Finset.univ.filter (fun p => sel p x)

theorem chosen_mem {P X : Type} [Fintype P] {sel : P → X → Prop} {x p} :
    p ∈ chosenSet sel x ↔ sel p x := by classical simp [chosenSet]

theorem selectBound {P : Type} [Fintype P] (w r : Nat) (hw : Fintype.card P ≤ w*2^r)
    {idx : Fin m ≃ Pin n} {g : List Gate} (ok : OK (m+2) g) (f : P → Finset (Pin n) → Prop)
    (hf : ∀ p, Signal idx g (f p)) :
    ∃ (h : List Gate) (sel : P → Finset (Pin n) → Prop), Extension m g h (27*Fintype.card P+24) r ∧
      (∀ p, Signal idx h (sel p)) ∧ (∀ p x, sel p x → f p x) ∧
      (∀ x, (∃ p, f p x) → ∃ p, sel p x) ∧
      ∀ x, (chosenSet sel x).card ≤ w := by
  classical
  let M := Fintype.card P
  have hex : ∃ d, M ≤ w*2^d := ⟨r,hw⟩
  let d := Nat.find hex
  have hd : M ≤ w*2^d := Nat.find_spec hex
  have dr : d ≤ r := Nat.find_min' hex hw
  have small : 2^d ≤ 2*(M+1) := by
    cases e : d with
    | zero => simp; omega
    | succ t =>
      have lo := Nat.find_min hex (show t < d by omega)
      have posw : 0 < w := by
        by_contra! hz
        have ew : w = 0 := by omega
        simp [ew] at hd lo
        omega
      have hh : 2^t ≤ w*2^t := by nlinarith [Nat.mul_le_mul_right (2^t) posw]
      rw [pow_succ]
      omega
  let eqv := Fintype.equivFin P
  let encode : Fin (2^d) ≃ Bits d := (Fintype.equivFinOfCardEq (α := Bits d) (by simp [Bits])).symm
  have wp (p : P) : 0 < w := by
    have h := (eqv p).isLt
    change _ < M at h
    by_contra! hz
    have ew : w = 0 := by omega
    simp [ew] at hd
    omega
  let group (p : P) := encode ⟨(eqv p).val / w, (Nat.div_lt_iff_lt_mul (wp p)).mpr (by
    rw [Nat.mul_comm]; exact (eqv p).isLt.trans_le hd)⟩
  let bucket (i : Bits d) := Finset.univ.filter (fun p => group p = i)
  have cb (i : Bits d) : (bucket i).card ≤ w := by
    calc
      _ ≤ (Finset.range w).card := by
        apply Finset.card_le_card_of_injOn (fun p => (eqv p).val % w)
        · intro p _
          exact Finset.mem_range.mpr (Nat.mod_lt _ (wp p))
        · intro p hp q hq he
          have eg := (Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm
          have ed := congrArg Fin.val (encode.injective eg)
          apply eqv.injective (Fin.ext _)
          have ep := Nat.mod_add_div (eqv p).val w
          have eq := Nat.mod_add_div (eqv q).val w
          change (eqv p).val / w = (eqv q).val / w at ed
          dsimp only at he
          rw [he,ed] at ep
          omega
      _ = _ := Finset.card_range _
  have sum : ∑ i, (bucket i).card = M := by
    simpa [bucket,M] using Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset P) Finset.univ group
  let bel (i : Bits d) x := ∃ p ∈ bucket i, f p x
  obtain ⟨h,e,bs⟩ := aggregate ok false bucket (fun _ => f) (fun _ p _ => hf p)
  obtain ⟨h',chosen,e',cs,sub,ex,uni⟩ := priority d e.ok bel bs
  obtain ⟨h'',e'',ss⟩ := pairs e'.ok true (fun p => (e.thenDo e').keep (hf p)) (fun p => cs (group p))
  let sel p x := f p x ∧ chosen (group p) x
  refine ⟨h'',sel,((e.thenDo e').thenDo e'').weaken (by rw [sum]; change _ ≤ 27*M+24; omega) (by omega),
    ss,fun _ _ h => h.1,?_,?_⟩
  · intro x hx
    obtain ⟨p,hp⟩ := hx
    obtain ⟨i,hi⟩ := ex x ⟨group p,p,by simp [bucket],hp⟩
    obtain ⟨q,hq,hfq⟩ := sub i x hi
    exact ⟨q,hfq,(Finset.mem_filter.mp hq).2.symm ▸ hi⟩
  · intro x
    by_cases h : ∃ i, chosen i x
    · obtain ⟨i,hi⟩ := h
      apply le_trans (Finset.card_le_card ?_) (cb i)
      intro p hp
      have hsel : sel p x := chosen_mem.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,uni _ _ x hsel.2 hi⟩
    · have hn : ∀ p, ¬sel p x := fun p hp => h ⟨_,hp.2⟩
      simp [chosenSet,hn]

theorem dec_eq (Q : Prop) (d e : Decidable Q) : @decide Q d = @decide Q e := by
  rw [Subsingleton.elim d e]

theorem incidence {I J : Type} [Fintype I] [Fintype J] [DecidableEq J] (S : I → Finset J) :
    ∑ j : J, (Finset.univ.filter (fun i => j ∈ S i)).card = ∑ i, (S i).card := by
  classical
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp

theorem legalCells {E T : Mask n} (p : perms E T) (x : Finset (Pin n)) :
    p.val ∈ legal E T x ↔ ∀ z : Cell n, pivot p.val z.1 = z.2 → allowed z x := by
  rw [leg]
  constructor
  · rintro ⟨_,h⟩ ⟨⟨b,i⟩,t⟩ ht j
    exact h _ (by simpa [uses,pin] using congrArg (fun t => phase t j) ht.symm)
  · intro h
    refine ⟨memp.mp p.property,?_⟩
    rintro ⟨b,i,j,v⟩ hv
    change v = phase (pivot p.val (b,i)) j at hv
    subst v
    exact h ((b,i),_) rfl j

theorem assemble {E T : Mask n} (idx : Fin m ≃ Pin n) (w r : Nat) (hw : (perms E T).card ≤ w*2^r)
    {G : Type} [Fintype G] [DecidableEq G] (cells : G → Finset (Cell n)) (needs : perms E T → Finset G)
    (cover : ∀ (p : perms E T) (z : Cell n), pivot p.val z.1 = z.2 ↔ ∃ j ∈ needs p, z ∈ cells j) :
    ∃ C, Works idx E T w r C ∧
      C.size ≤ 64*n*n + 28*(perms E T).card + 24 + 2*(∑ j, (cells j).card) + 2*∑ p, (needs p).card := by
  classical
  let P := ↥(perms E T)
  let f (p : P) (x : Finset (Pin n)) := p.val ∈ legal E T x
  obtain ⟨g1,e1,s1⟩ := allowCircuit idx
  let valid (j : G) x := ∀ z ∈ cells j, allowed z x
  obtain ⟨g2,e2,s2⟩ := aggregate e1.ok true cells (fun _ => allowed) (fun _ z _ => s1 z)
  obtain ⟨g3,e3,s3⟩ := aggregate e2.ok true needs (fun _ => valid) (fun _ j _ => s2 j)
  have sf (p : P) : Signal idx g3 (f p) := by
    apply (s3 p).congr
    intro x
    rw [show f p x ↔ _ from legalCells p x]
    simp only [agg,ite_true,valid]
    constructor
    · intro h z hz
      obtain ⟨j,hj,hz'⟩ := (cover p z).mp hz
      exact h j hj z hz'
    · intro h j hj z hz
      exact h z ((cover p z).mpr ⟨j,hj,hz⟩)
  obtain ⟨g4,sel,e4,s4,sub,ex,cap⟩ := selectBound (P := P) w r (by simpa [P] using hw) e3.ok f sf
  obtain ⟨g5,e5,s5⟩ := aggregate e4.ok false (fun _ : Unit => (Finset.univ : Finset P))
    (fun _ => sel) (fun _ p _ => s4 p)
  have so : Signal idx g5 (fun x => (legal E T x).Nonempty) := by
    apply (s5 ()).congr
    intro x
    simp only [agg,Bool.false_eq_true,ite_false,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨p,hp⟩
      exact ⟨p,sub p x hp⟩
    · rintro ⟨p,hp⟩
      exact ex x ⟨⟨p,memp.mpr (leg.mp hp).1⟩,hp⟩
  let owners (j : G) := Finset.univ.filter (fun p : P => j ∈ needs p)
  let users (z : Cell n) := Finset.univ.filter (fun j : G => z ∈ cells j)
  let active (j : G) x := ∃ p ∈ owners j, sel p x
  obtain ⟨g6,e6,s6⟩ := aggregate e5.ok false owners (fun _ => sel) (fun _ p _ => e5.keep (s4 p))
  obtain ⟨g7,e7,s7⟩ := aggregate e6.ok false users (fun _ => active) (fun _ j _ => s6 j)
  let pv (p : P) := pivot p.val
  have sc (z : Cell n) : Signal idx g7 (seen pv sel z) := by
    apply (s7 z).congr
    intro x
    simp only [agg,Bool.false_eq_true,ite_false,users,owners,active,Finset.mem_filter,Finset.mem_univ,
      true_and,seen,pv]
    constructor
    · rintro ⟨j,hj,p,hp,hs⟩
      exact ⟨p,hs,(cover p z).mpr ⟨j,hp,hj⟩⟩
    · rintro ⟨p,hp,hz⟩
      obtain ⟨j,hj,hm⟩ := (cover p z).mp hz
      exact ⟨j,hm,p,hj,hp⟩
  obtain ⟨g8,e8,s8⟩ := reportCircuit e7.ok pv sel sc
  obtain ⟨out,hout,oval⟩ := (((e6.thenDo e7).thenDo e8).keep so)
  choose tap bounds taps using s8
  let C : Circuit := ⟨g8,out⟩
  have ee := (((((((e1.thenDo e2).thenDo e3).thenDo e4).thenDo e5).thenDo e6).thenDo e7).thenDo e8)
  obtain ⟨g,eq,ok,len,nc⟩ := ee
  simp only [List.nil_append] at eq
  subst g
  have hfan : PEqualNP.MetaComplexity.FanInTwo C := by
    intro gate hg
    obtain ⟨hop,hl⟩ := OK_ops _ _ ok gate hg
    exact ⟨by rcases hop with h|h|h <;> simp [h],hl⟩
  have back : PEqualNP.MetaComplexity.NestedCover.ReadsBack (m+2) C := by
    intro j hj i hi
    have e : PEqualNP.MetaComplexity.NestedCover.gateAt C j = g8[j] := List.getD_eq_getElem _ _ hj
    rw [e] at hi
    exact (ok j hj).2.2 i hi
  refine ⟨C,⟨hfan,back,hout,by simpa [C,PEqualNP.NotBracket.notCount] using nc,(fun a b => ⟨tap a b,bounds a b⟩),?_⟩,?_⟩
  · intro x
    let V := (chosenSet sel x).image (fun p : P => p.val)
    have memV (q : Perm n) : q ∈ V ↔ ∃ p : P, sel p x ∧ p.val = q := by simp [V,chosen_mem]
    have vsub : V ⊆ legal E T x := by
      intro q hq
      obtain ⟨p,hp,rfl⟩ := (memV q).mp hq
      exact sub p x hp
    refine ⟨oval x,V,vsub,(Finset.card_image_le.trans (cap x)),
      ⟨fun h => h.mono vsub,?_⟩,?_⟩
    · rintro ⟨q,hq⟩
      obtain ⟨p,hp⟩ := ex x ⟨⟨q,memp.mpr (leg.mp hq).1⟩,hq⟩
      exact ⟨_,(memV _).mpr ⟨p,hp,rfl⟩⟩
    · intro a b
      apply (taps a b x).trans
      constructor
      · rintro ⟨p,hp,hb⟩
        exact ⟨p,(memV _).mpr ⟨p,hp,rfl⟩,(dec_eq _ _ _).trans hb⟩
      · rintro ⟨q,hq,hb⟩
        obtain ⟨p,hp,rfl⟩ := (memV _).mp hq
        exact ⟨p,hp,(dec_eq _ _ _).trans hb⟩
  · change g8.length ≤ _
    simp only [owners,users,incidence,Finset.sum_const,Finset.card_univ,Fintype.card_unit,
      one_nsmul,P,Fintype.card_coe] at len
    nlinarith

theorem basicBuild {E T : Mask n} (idx : Fin m ≃ Pin n) (w r : Nat) (hw : (perms E T).card ≤ w*2^r)
    (hc : (perms E T).card ≤ n*n) :
    ∃ C, Works idx E T w r C ∧ C.size ≤ 256*(n+1)^3 := by
  classical
  let P := ↥(perms E T)
  let sig (p : P) := Finset.univ.image (fun i : Row n => (i,pivot p.val i))
  let need (p : P) : Finset P := {p}
  obtain ⟨C,hw',sz⟩ := assemble idx w r hw sig need (by
    rintro p ⟨row,t⟩
    simp [need,sig])
  refine ⟨C,hw',sz.trans ?_⟩
  have cost : ∑ p, (sig p).card ≤ (perms E T).card*(2*n) := by
    simpa [P,Row] using Finset.sum_le_sum (s := (Finset.univ : Finset P)) (fun p _ =>
      Finset.card_image_le (s := Finset.univ) (f := fun i : Row n => (i,pivot p.val i)))
  have needcost : ∑ p, (need p).card = (perms E T).card := by simp [need,P]
  rw [needcost]
  nlinarith [Nat.mul_le_mul_right n hc]
theorem cut {E : Mask n} (h0 : (perms E ∅).card = 0) :
    ∃ A B : Finset (V n), B.card < A.card ∧ (∀ i ∈ A, ∀ j, (i,j) ∈ E → j ∈ B) ∧
      ∀ a : V n × V n, (perms E {a}).card = 1 → a.1 ∈ A ∧ a.2 ∉ B := by
  classical
  let r := fun i j : V n => (i,j) ∈ E
  have hn : ¬ ∃ f : V n → V n, Function.Injective f ∧ ∀ i, r i (f i) := by
    rintro ⟨f,hi,h⟩
    let p := Equiv.ofBijective f ⟨hi,Finite.surjective_of_injective hi⟩
    exact noPerm.mp h0 p (fun i => Finset.mem_union_left _ (h i))
  have h := (Fintype.all_card_le_filter_rel_iff_exists_injective r).not.mpr hn
  push Not at h
  obtain ⟨A,hA⟩ := h
  let B := Finset.univ.filter (fun j => ∃ i ∈ A, r i j)
  have hlt : B.card < A.card := by
    convert hA using 1
    congr 1
    ext j
    simp [B]
  have sub : ∀ i ∈ A, ∀ j, (i,j) ∈ E → j ∈ B := by
    intro i hi j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hi, hj⟩
  refine ⟨A,B,hlt,sub,?_⟩
  intro a ha
  obtain ⟨p,hp,_⟩ := onePerm.mp ha
  by_contra hn
  apply (Nat.not_le_of_gt hlt)
  apply Finset.card_le_card_of_injOn p _ p.injective.injOn
  intro i hi
  rcases Finset.mem_union.mp (hp i) with he|he
  · exact sub i hi _ he
  · obtain rfl := (Finset.mem_singleton.mp he).symm
    by_contra hB
    exact hn ⟨hi,hB⟩

theorem triangle {s u v : V n} (hu : u ≠ s) (hv : v ≠ s) (huv : u ≠ v) :
    ∃ p : Perm n, p s = v ∧ p v = u ∧ p u = s ∧ ∀ i, i ≠ s → i ≠ u → i ≠ v → p i = i := by
  refine ⟨(Equiv.swap s v).trans (Equiv.swap s u), ?_⟩
  simp [Equiv.swap_apply_def, hu, hv, huv, Ne.symm huv]
  intro i h1 h2 h3
  simp [h1,h2,h3]

theorem obstruct {s u v : V n} {E Q : Mask n} (hu : u ≠ s) (hv : v ≠ s) (huv : u ≠ v)
    (hd : ∀ i, i ≠ s → (i,i) ∈ E) (he : (v,u) ∈ E)
    (hc : (u,s) ∉ E) (hr : (s,v) ∉ E)
    (h0 : (perms E ∅).card = 0) (h1 : ∀ a ∈ Q, (perms E {a}).card = 1)
    (hQ : (u,s) ∈ Q) (hQ' : (s,v) ∈ Q) : (perms E Q).card ≠ Q.card := by
  intro h
  obtain ⟨p,hs,hv',hu',ho⟩ := triangle hu hv huv
  have hp : good E Q p := by
    intro i
    by_cases his : i = s
    · simpa [his,hs] using Finset.mem_union_right E hQ'
    by_cases hiu : i = u
    · simpa [hiu,hu'] using Finset.mem_union_right E hQ
    by_cases hiv : i = v
    · simpa [hiv,hv'] using Finset.mem_union_left Q he
    rw [ho i his hiu hiv]
    exact Finset.mem_union_left _ (hd i his)
  obtain ⟨a,_,ha⟩ := (counted h0 h1).mp h p hp
  have hA := ha u
  have hB := ha s
  rw [hu'] at hA
  rw [hs] at hB
  have ea := Finset.mem_singleton.mp ((Finset.mem_union.mp hA).resolve_left hc)
  have eb := Finset.mem_singleton.mp ((Finset.mem_union.mp hB).resolve_left hr)
  exact hu (congrArg Prod.fst (ea.trans eb.symm))

theorem splice {L R : Finset (V n)} {u v z : V n} {p q : Perm n}
    (ul : u ∈ L) (vr : v ∈ R) (zl : z ∈ L) (qz : q z = v)
    (pl : ∀ i ∈ L, i ≠ u → p i ∉ R) (qr : ∀ i, i ∉ L → q i ∈ R) :
    ∃ t : Perm n, t u = v ∧ (∀ i ∈ L, i ≠ u → t i = p i) ∧ ∀ i, i ∉ L → t i = q i := by
  classical
  let f := fun i : V n => if i = u then v else if i ∈ L then p i else q i
  have hinj : Function.Injective f := by
    intro a b hab
    have ip := @p.injective
    have iq := @q.injective
    simp only [f] at hab
    split_ifs at hab <;> grind
  refine ⟨Equiv.ofBijective f ⟨hinj,Finite.surjective_of_injective hinj⟩, ?_⟩
  change f u = v ∧ _
  refine ⟨by simp [f],fun i hi hn => by change f i = _; simp [f,hi,hn],fun i hi => ?_⟩
  have hn : i ≠ u := fun e => hi (e ▸ ul)
  change f i = _
  simp [f,hn,hi]

def fit (E : Mask n) (u v : V n) (p : Perm n) := p u = v ∧ ∀ i, i ≠ u → (i,p i) ∈ E

theorem fit_iff {E : Mask n} (h0 : (perms E ∅).card = 0) {u v : V n} {p : Perm n} :
    fit E u v p ↔ good E {(u,v)} p := by
  constructor
  · rintro ⟨hu,h⟩ i
    by_cases hi : i = u
    · simp [hi,hu]
    · exact Finset.mem_union_left _ (h i hi)
  · intro h
    refine ⟨(forced h0 h).1,fun i hi => ?_⟩
    exact (Finset.mem_union.mp (h i)).resolve_right (by simp [hi])

theorem combine {E : Mask n} {L R : Finset (V n)}
    (front : ∀ i ∈ L, ∀ j ∈ R, (i,j) ∉ E)
    (back : ∀ i j, i ∉ L → (i,j) ∈ E → j ∈ R)
    {u v z y : V n} {p q : Perm n} (ul : u ∈ L) (vr : v ∈ R) (zl : z ∈ L)
    (hp : fit E u y p) (hq : fit E z v q) :
    ∃ t : Perm n, fit E u v t ∧ (∀ i ∈ L, i ≠ u → t i = p i) ∧ ∀ i, i ∉ L → t i = q i := by
  have hl : ∀ i ∈ L, i ≠ u → p i ∉ R := fun i hi hn hj => front _ hi _ hj (hp.2 _ hn)
  have hz : ∀ i, i ∉ L → i ≠ z := fun i hi e => hi (e ▸ zl)
  obtain ⟨t,ht,hl',hr'⟩ := splice ul vr zl hq.1 hl (fun i hi => back _ _ hi (hq.2 i (hz i hi)))
  refine ⟨t,⟨ht,?_⟩,hl',hr'⟩
  intro i hn
  by_cases hi : i ∈ L
  · rw [hl' i hi hn]
    exact hp.2 i hn
  · rw [hr' i hi]
    exact hq.2 i (hz i hi)

theorem rectangle (s : Fin n) {E T : Mask n} (hd : ∀ i, (i,i) ∈ E ↔ i ≠ s)
    (hc : ∀ X ⊆ T, (perms E X).card = X.card) (sat : T.card = (n+1)^2 / 4) :
    ∃ L R : Finset (Fin n), T = L.product R ∧ s ∈ L ∧ s ∈ R ∧
      (∀ i ∈ L, ∀ j ∈ R, (i,j) ∉ E) ∧ (∀ i j, i ∉ L → (i,j) ∈ E → j ∈ R) := by
  classical
  have h0 : (perms E ∅).card = 0 := hc ∅ (Finset.empty_subset _)
  have h1 : ∀ a ∈ T, (perms E {a}).card = 1 := fun a ha => by
    simpa using hc {a} (Finset.singleton_subset_iff.mpr ha)
  obtain ⟨L,B,hlt,sub,hcut⟩ := cut h0
  have sl : s ∈ L := by
    by_contra hn
    have sb : L ⊆ B := fun i hi => sub _ hi _ ((hd i).mpr (fun e => hn (e ▸ hi)))
    exact (Nat.not_le_of_gt hlt) (Finset.card_le_card sb)
  have eq : L.erase s = B := by
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨hn,hl⟩ := Finset.mem_erase.mp hi
      exact sub _ hl _ ((hd i).mpr hn)
    · rw [Finset.card_erase_of_mem sl]
      omega
  let R := Bᶜ
  have sr : s ∈ R := by simp [R,← eq]
  have hT : T ⊆ L.product R := by
    rintro ⟨i,j⟩ ha
    obtain ⟨hl,hr⟩ := hcut _ (h1 _ ha)
    exact Finset.mem_product.mpr ⟨hl,Finset.mem_compl.mpr hr⟩
  have sum : L.card + R.card = n+1 := by
    have hle := Finset.card_le_univ B
    have h := Finset.card_erase_add_one sl
    rw [eq] at h
    simp only [R,Finset.card_compl,Fintype.card_fin]
    simp only [Fintype.card_fin] at hle
    omega
  have full : T = L.product R := by
    apply Finset.eq_of_subset_of_card_le hT
    have cp : (L.product R).card = L.card*R.card := Finset.card_product L R
    rw [cp,sat]
    have h := four_mul_le_sq_add L.card R.card
    rw [sum,Nat.mul_assoc] at h
    omega
  have front : ∀ i ∈ L, ∀ j ∈ R, (i,j) ∉ E := fun i hi j hj he => (Finset.mem_compl.mp hj) (sub _ hi _ he)
  refine ⟨L,R,full,sl,sr,front,?_⟩
  intro v u vl he
  by_contra ur
  have ul : u ∈ L := by
    have h : u ∈ B := by simpa [R] using ur
    exact Finset.mem_of_mem_erase (eq.symm ▸ h)
  have vr : v ∈ R := by simp [R,← eq,vl]
  have un : u ≠ s := fun e => ur (e ▸ sr)
  have vn : v ≠ s := fun e => vl (e ▸ sl)
  let X : Mask n := {(u,s),(s,v)}
  have hx : X ⊆ T := by
    rw [full]
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl|ha
    · exact Finset.mem_product.mpr ⟨ul,sr⟩
    · obtain rfl := Finset.mem_singleton.mp ha
      exact Finset.mem_product.mpr ⟨sl,vr⟩
  exact obstruct un vn (fun e => vl (e ▸ ul)) (fun i => (hd i).mpr) he (front _ ul _ sr)
    (front _ sl _ vr) h0 (fun a ha => h1 a (hx ha)) (by simp [X]) (by simp [X]) (hc X hx)

theorem compatible {E : Mask n} {L R : Finset (Fin n)} (s : Fin n) (sl : s ∈ L) (sr : s ∈ R)
    (front : ∀ i ∈ L, ∀ j ∈ R, (i,j) ∉ E) (back : ∀ i j, i ∉ L → (i,j) ∈ E → j ∈ R)
    (hd : ∀ i, (i,i) ∈ E ↔ i ≠ s) (hc : ∀ X ⊆ L.product R, (perms E X).card = X.card) :
    ∃ (left right : Fin n → Perm n) (edge : perms E (L.product R) → Fin n × Fin n),
    ∀ p, let u := (edge p).1
         let v := (edge p).2
         p.val u = v ∧ u ∈ L ∧ v ∈ R ∧
         (∀ i ∈ L, i ≠ u → p.val i = left u i) ∧
         (∀ i, i ∉ L → p.val i = right v i) ∧
         (∀ j, j ∉ R → p.val.symm j = (left u).symm j) ∧
         (∀ j ∈ R, j ≠ v → p.val.symm j = (right v).symm j) := by
  classical
  have h0 : (perms E ∅).card = 0 := hc ∅ (Finset.empty_subset _)
  have h1 : ∀ a ∈ L.product R, (perms E {a}).card = 1 := fun a ha => by
    simpa using hc {a} (Finset.singleton_subset_iff.mpr ha)
  have ex (u v : Fin n) (hu : u ∈ L) (hv : v ∈ R) : ∃! p, fit E u v p := by
    simpa only [fit_iff h0] using onePerm.mp (h1 (u,v) (Finset.mem_product.mpr ⟨hu,hv⟩))
  choose l hl hlu using fun u : L => ex u s u.property sr
  choose r hr hru using fun v : R => ex s v sl v.property
  let left (u : Fin n) := if h : u ∈ L then l ⟨u,h⟩ else Equiv.refl _
  let right (v : Fin n) := if h : v ∈ R then r ⟨v,h⟩ else Equiv.refl _
  have cov := (counted h0 h1).mp (hc _ (Finset.Subset.refl _))
  choose edge hm hfit using fun p : perms E (L.product R) => cov p (memp.mp p.property)
  refine ⟨left,right,edge,?_⟩
  intro p
  let u := (edge p).1
  let v := (edge p).2
  obtain ⟨ul,vr⟩ := Finset.mem_product.mp (hm p)
  change u ∈ L at ul
  change v ∈ R at vr
  have fp : fit E u v p.val := (fit_iff h0).mpr (hfit p)
  have hs : fit E s s (Equiv.refl _) := ⟨rfl,fun i => (hd i).mpr⟩
  obtain ⟨l',fl',hll,_⟩ := combine front back ul sr sl fp hs
  obtain ⟨r',fr',_,hrr⟩ := combine front back sl vr ul hs fp
  have eqL : l' = left u := by simpa only [left,dite_eq_left ul] using hlu ⟨u,ul⟩ _ fl'
  have eqR : r' = right v := by simpa only [right,dite_eq_left vr] using hru ⟨v,vr⟩ _ fr'
  rw [eqL] at hll
  rw [eqR] at hrr
  refine ⟨fp.1,ul,vr,fun i hi hn => (hll i hi hn).symm,fun i hi => (hrr i hi).symm,?_,?_⟩
  · intro j hj
    let i := p.val.symm j
    have e : p.val i = j := p.val.apply_symm_apply j
    have iu : i ≠ u := fun h => hj (e ▸ h ▸ fp.1.symm ▸ vr)
    have il : i ∈ L := by
      by_contra hn
      exact hj (e ▸ back _ _ hn (fp.2 _ iu))
    apply (left u).injective
    exact (hll i il iu).trans (e.trans ((left u).apply_symm_apply j).symm)
  · intro j jr jv
    let i := p.val.symm j
    have e : p.val i = j := p.val.apply_symm_apply j
    have iu : i ≠ u := fun h => jv (e.symm.trans (h ▸ fp.1))
    have il : i ∉ L := fun hi => front i hi j jr (e ▸ fp.2 i iu)
    apply (right v).injective
    exact (hrr i il).trans (e.trans ((right v).apply_symm_apply j).symm)

abbrev Part (n : Nat) := Fin n ⊕ Fin n ⊕ (Fin n × Fin n)

theorem compactBuild {E : Mask n} {L R : Finset (Fin n)} (s : Fin n) (sl : s ∈ L) (sr : s ∈ R)
    (front : ∀ i ∈ L, ∀ j ∈ R, (i,j) ∉ E) (back : ∀ i j, i ∉ L → (i,j) ∈ E → j ∈ R)
    (hd : ∀ i, (i,i) ∈ E ↔ i ≠ s) (hc : ∀ X ⊆ L.product R, (perms E X).card = X.card)
    (idx : Fin m ≃ Pin n) (w r : Nat) (hw : (perms E (L.product R)).card ≤ w*2^r) :
    ∃ C, Works idx E (L.product R) w r C ∧ C.size ≤ 256*(n+1)^2 := by
  classical
  obtain ⟨left,right,edge,props⟩ := compatible s sl sr front back hd hc
  let P := ↥(perms E (L.product R))
  let luse (u : Fin n) (row : Row n) := if row.1 then row.2 ∉ R else row.2 ∈ L ∧ row.2 ≠ u
  let ruse (v : Fin n) (row : Row n) := if row.1 then row.2 ∈ R ∧ row.2 ≠ v else row.2 ∉ L
  let partCells (p : Perm n) (useRow : Row n → Prop) :=
    (Finset.univ.filter useRow).image (fun i => (i,pivot p i))
  let sig : Part n → Finset (Cell n) := Sum.elim (fun u => partCells (left u) (luse u))
    (Sum.elim (fun v => partCells (right v) (ruse v))
      (fun a => {((false,a.1),a.2),((true,a.2),a.1)}))
  let need (p : P) : Finset (Part n) := {Sum.inl (edge p).1,Sum.inr (Sum.inl (edge p).2),Sum.inr (Sum.inr (edge p))}
  have pm (p : Perm n) (useRow : Row n → Prop) (row : Row n) (t : Fin n) :
      (row,t) ∈ partCells p useRow ↔ useRow row ∧ pivot p row = t := by
    constructor
    · intro hz
      obtain ⟨j,hj,e⟩ := Finset.mem_image.mp hz
      obtain rfl := congrArg Prod.fst e
      exact ⟨(Finset.mem_filter.mp hj).2,congrArg Prod.snd e⟩
    · rintro ⟨hu,he⟩
      exact Finset.mem_image.mpr ⟨row,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩,Prod.ext rfl he⟩
  obtain ⟨C,hc',sz⟩ := assemble idx w r hw sig need (by
    rintro p ⟨⟨b,i⟩,t⟩
    obtain ⟨ep,ul,vr,hl,hr,hl',hr'⟩ := props p
    have es := p.val.symm_apply_apply (edge p).1
    rw [ep] at es
    have split : (∃ j ∈ need p, ((b,i),t) ∈ sig j) ↔
        ((b,i),t) ∈ sig (Sum.inl (edge p).1) ∨ ((b,i),t) ∈ sig (Sum.inr (Sum.inl (edge p).2)) ∨
          ((b,i),t) ∈ sig (Sum.inr (Sum.inr (edge p))) := by simp [need]
    rw [split]
    cases b <;> simp only [sig,Sum.elim_inl,Sum.elim_inr,pm,pivot,luse,ruse,ite_true,
      Bool.false_eq_true,ite_false,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,true_and,
      false_and,or_false,false_or,Bool.true_eq_false] <;> grind)
  refine ⟨C,hc',sz.trans ?_⟩
  have partSize p f : (partCells p f).card ≤ 2*n := by
    apply Finset.card_image_le.trans
    simpa [Row] using Finset.card_le_univ (Finset.univ.filter f)
  let weight : Part n → Nat := Sum.elim (fun _ => 2*n) (Sum.elim (fun _ => 2*n) (fun _ => 2))
  have weightBound (j : Part n) : (sig j).card ≤ weight j := by
    rcases j with u|v
    · exact partSize _ _
    rcases v with v|a
    · exact partSize _ _
    · apply (Finset.card_insert_le _ _).trans
      simp [weight]
  have wsum : ∑ j, weight j = 6*n*n := by
    change ∑ j : Fin n ⊕ Fin n ⊕ (Fin n × Fin n), weight j = _
    simp [weight,Fintype.sum_sum_type]
    ring
  have cost := Finset.sum_le_sum (s := Finset.univ) (fun j _ => weightBound j)
  rw [wsum] at cost
  have nc (p : P) : (need p).card ≤ 3 := by
    apply (Finset.card_insert_le _ _).trans
    have h := Finset.card_insert_le (Sum.inr (Sum.inl (edge p).2) : Part n) {Sum.inr (Sum.inr (edge p))}
    simp only [Finset.card_singleton] at h
    omega
  have needcost : ∑ p, (need p).card ≤ (perms E (L.product R)).card*3 := by
    simpa [P] using Finset.sum_le_sum (s := Finset.univ) (fun p _ => nc p)
  have hm : (perms E (L.product R)).card ≤ n*n := by
    have cp : (L.product R).card = L.card*R.card := Finset.card_product L R
    rw [hc _ (Finset.Subset.refl _),cp]
    exact Nat.mul_le_mul (by simpa using Finset.card_le_univ L) (by simpa using Finset.card_le_univ R)
  nlinarith

theorem upper {E T : Mask n} (s : Fin n) (hd : ∀ i, (i,i) ∈ E ↔ i ≠ s)
    (hc : ∀ X ⊆ T, (perms E X).card = X.card) (idx : Fin m ≃ Pin n) (w r : Nat)
    (hw : T.card ≤ w*2^r) :
    ∃ C, Works idx E T w r C ∧ C.size ≤ if T.card = (n+1)^2/4 then 256*(n+1)^2 else 256*(n+1)^3 := by
  have eq := hc T (Finset.Subset.refl _)
  split
  next sat =>
    obtain ⟨L,R,rfl,sl,sr,hf,hb⟩ := rectangle s hd hc sat
    exact compactBuild s sl sr hf hb hd hc idx w r (eq ▸ hw)
  next =>
    exact basicBuild idx w r (eq ▸ hw) (by rw [eq]; simpa [V] using Finset.card_le_univ T)

theorem filtersEq {α : Type} (p q : α → Prop) (d : DecidablePred p) (e : DecidablePred q)
    (h : p = q) : @Finset.filter α p d = @Finset.filter α q e := by
  subst q
  rw [Subsingleton.elim d e]

theorem unionsEq {α : Type} (d e : DecidableEq α) (S T : Finset α) :
    (letI := d; S ∪ T) = (letI := e; S ∪ T) := by rw [Subsingleton.elim d e]

end PEqualNP.Outside.L_meta_60933_aux

theorem PEqualNP.Outside.L_meta_60933 :
∀ (n : Nat) (s : Fin n) (E T : Finset (Fin n × Fin n)),
  Disjoint E T → (∀ i, (i,i) ∈ E ↔ i ≠ s) →
  (∀ X : Finset (Fin n × Fin n), X ⊆ T →
    (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => ∀ i, (i,π i) ∈ E ∪ X)).card = X.card) →
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let I := Fin n
  let A := Bool × I × I × Fin 3
  let m := 6*n*n
  let phase := fun (pivot step : I) => (if step < pivot then 0 else if step = pivot then 1 else 2 : Fin 3)
  let used := fun (π : Equiv.Perm I) (a : A) =>
    a.2.2.2 = phase (if a.1 then π.symm a.2.1 else π a.2.1) a.2.2.1
  ∀ (idx : Fin m ≃ A) (w r : Nat),
    let works := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
      PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack (m+2) C ∧ C.output < m+2+C.size ∧
      PEqualNP.NotBracket.notCount C ≤ r ∧
      ∃ tap : A → Bool → Fin (m+2+C.size), ∀ on : Finset A,
        let wires := List.ofFn (fun i : Fin m => decide (idx i ∈ on)) ++ [false,true]
        let legal := Finset.univ.filter (fun π : Equiv.Perm I =>
          (∀ i, (i,π i) ∈ E ∪ T) ∧ ∀ a, used π a → a ∈ on)
        (C.eval wires = true ↔ legal.Nonempty) ∧
        ∃ W : Finset (Equiv.Perm I), W ⊆ legal ∧ W.card ≤ w ∧
          (W.Nonempty ↔ legal.Nonempty) ∧
          ∀ a b, ((C.wires wires).getD (tap a b).val false = true ↔
            ∃ π ∈ W, decide (used π a) = b)
    (∀ C, works C → T.card ≤ w*2^r) ∧
    (T.card ≤ w*2^r → ∃ C, works C ∧
      C.size ≤ if T.card = (n+1)^2 / 4 then 256*(n+1)^2 else 256*(n+1)^3) := by
  intro n s E T _ hd hc I A m phase used idx w r works
  have ph : phase = L_meta_60933_aux.phase := by
    funext t j
    dsimp only [phase,L_meta_60933_aux.phase]
    split_ifs <;> rfl
  have us : used = L_meta_60933_aux.uses := by
    funext p a
    dsimp only [used,L_meta_60933_aux.uses,L_meta_60933_aux.pivot]
    rw [ph]
    cases h : a.1 <;> simp
  have eq (C : CircuitLowerBounds.Circuit) : works C ↔ L_meta_60933_aux.Works idx E T w r C := by
    dsimp only [works,L_meta_60933_aux.Works,L_meta_60933_aux.input,L_meta_60933_aux.legal,
      L_meta_60933_aux.good,I,A,m]
    rw [us]
    congr!
    all_goals
      apply L_meta_60933_aux.filtersEq
      funext p
      apply propext
      apply and_congr_left
      intro _
      apply forall_congr'
      intro i
      apply Iff.of_eq
      apply congrArg (fun S : Finset (Fin n × Fin n) => (i,p i) ∈ S)
      apply L_meta_60933_aux.unionsEq
  refine ⟨fun C h => L_meta_60933_aux.lower s idx hc ((eq C).mp h),?_⟩
  intro h
  obtain ⟨C,hC,hs⟩ := L_meta_60933_aux.upper s hd hc idx w r h
  refine ⟨C,(eq C).mpr hC,?_⟩
  split_ifs at hs ⊢ <;> assumption

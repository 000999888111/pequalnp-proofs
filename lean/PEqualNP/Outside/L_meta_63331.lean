import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63331

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open Finset

abbrev Val := ℕ → Bool
abbrev Signal := Val → Bool

def Depends (S : Finset ℕ) (F : Signal) : Prop :=
  ∀ x y, (∀ i ∈ S, x i = y i) → F x = F y

def mix (op a b : Bool) : Bool := if op then a || b else a && b

theorem mix_mono (op : Bool) {a b c d : Bool} (ha : a ≤ c) (hb : b ≤ d) :
    mix op a b ≤ mix op c d := by
  cases op <;> cases a <;> cases b <;> cases c <;> cases d <;> simp_all [mix]

inductive ReadOnce : Finset ℕ → Signal → Prop where
  | leaf (i : ℕ) : ReadOnce {i} (fun x => x i)
  | node {S T : Finset ℕ} {F G : Signal} (op : Bool) :
      Disjoint S T → ReadOnce S F → ReadOnce T G →
        ReadOnce (S ∪ T) (fun x => mix op (F x) (G x))

theorem ReadOnce.depends {S F} (h : ReadOnce S F) : Depends S F := by
  induction h with
  | leaf i => exact fun x y e => e i (mem_singleton_self i)
  | node op _ _ _ hF hG =>
    intro x y e
    simp only [hF x y (fun i hi => e i (mem_union_left _ hi)),
      hG x y (fun i hi => e i (mem_union_right _ hi))]

theorem ReadOnce.mono {S F} (h : ReadOnce S F) : Monotone F := by
  induction h with
  | leaf i => exact fun _ _ h => h i
  | node op _ _ _ hF hG => exact fun _ _ h => mix_mono op (hF h) (hG h)

theorem erase_union_left {S T : Finset ℕ} {k : ℕ} (hk : k ∉ T) :
    (S ∪ T).erase k = S.erase k ∪ T := by
  ext i
  simp only [mem_erase, mem_union]
  by_cases h : i = k
  · subst i; simp [hk]
  · simp [h]

theorem update_agree {U : Finset ℕ} {k : ℕ} (hk : k ∉ U) (x : Val) (b : Bool) :
    ∀ i ∈ U, Function.update x k b i = x i := by
  intro i hi
  exact Function.update_of_ne (by aesop) _ _

theorem ReadOnce.replace {S A : Finset ℕ} {F G : Signal} (hF : ReadOnce S F)
    (hG : ReadOnce A G) {k : ℕ} (hk : k ∈ S) (hd : Disjoint (S.erase k) A) :
    ReadOnce (S.erase k ∪ A) (fun x => F (Function.update x k (G x))) := by
  induction hF with
  | leaf i =>
    have e : k = i := mem_singleton.mp hk
    subst k
    simpa using hG
  | @node S T F H op hst hF hH ihF ihH =>
    by_cases hks : k ∈ S
    · have hkt : k ∉ T := fun hkt => disjoint_left.mp hst hks hkt
      rw [erase_union_left hkt, union_right_comm]
      have hSA : Disjoint (S.erase k) A := by
        apply disjoint_left.mpr
        intro i hi ha
        exact disjoint_left.mp hd (by simp only [mem_erase, mem_union] at hi ⊢; tauto) ha
      have hAT : Disjoint A T := by
        apply disjoint_left.mpr
        intro i ha ht
        exact disjoint_left.mp hd (mem_erase.mpr ⟨by aesop, mem_union_right _ ht⟩) ha
      have hw : Disjoint (S.erase k ∪ A) T := disjoint_union_left.mpr
        ⟨hst.mono_left (erase_subset _ _), hAT⟩
      have e : ∀ x : Val, H (Function.update x k (G x)) = H x :=
        fun x => hH.depends _ _ (update_agree hkt x _)
      simpa only [e] using ReadOnce.node op hw (ihF hks hSA) hH
    · have hkt : k ∈ T := (mem_union.mp hk).resolve_left hks
      rw [union_comm S T, erase_union_left hks, union_right_comm, union_comm _ S]
      have hTA : Disjoint (T.erase k) A := by
        apply disjoint_left.mpr
        intro i hi ha
        exact disjoint_left.mp hd (by simp only [mem_erase, mem_union] at hi ⊢; tauto) ha
      have hSA : Disjoint S A := by
        apply disjoint_left.mpr
        intro i hs ha
        exact disjoint_left.mp hd (mem_erase.mpr ⟨by aesop, mem_union_left _ hs⟩) ha
      have hw : Disjoint S (T.erase k ∪ A) := disjoint_union_right.mpr
        ⟨hst.mono_right (erase_subset _ _), hSA⟩
      have e : ∀ x : Val, F (Function.update x k (G x)) = F x :=
        fun x => hF.depends _ _ (update_agree hks x _)
      simpa only [e] using ReadOnce.node op hw hF (ihH hkt hTA)

def gateSignal (g : Gate) (x : Val) : Bool := g.op.eval (g.inputs.map x)

theorem gate_depends (g : Gate) : Depends g.inputs.toFinset (gateSignal g) := by
  intro x y h
  unfold gateSignal
  congr 1
  exact List.map_congr_left (fun i hi => h i (List.mem_toFinset.mpr hi))

theorem gate_mono {g : Gate} (h : g.op = .and ∨ g.op = .or) : Monotone (gateSignal g) := by
  intro x y hxy
  apply Bool.le_iff_imp.mpr
  change g.op.eval (g.inputs.map x) = true → g.op.eval (g.inputs.map y) = true
  rcases h with h | h <;> rw [h] <;> simp only [GateOp.eval]
  · simp only [List.all_eq_true, List.mem_map, id_eq, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    exact fun hx i hi => Bool.le_iff_imp.mp (hxy i) (hx i hi)
  · simp only [List.any_eq_true, List.mem_map, id_eq, exists_exists_and_eq_and]
    rintro ⟨i, hi, ht⟩
    exact ⟨i, hi, Bool.le_iff_imp.mp (hxy i) ht⟩

theorem tight_gate {g : Gate} {R : Finset ℕ} (ho : g.op = .and ∨ g.op = .or)
    (hl : g.inputs.length ≤ 2) (hc : (R ∪ g.inputs.toFinset).card = R.card + 2) :
    Disjoint R g.inputs.toFinset ∧ ReadOnce g.inputs.toFinset (gateSignal g) := by
  obtain ⟨op, l⟩ := g
  change l.length ≤ 2 at hl
  change (R ∪ l.toFinset).card = R.card + 2 at hc
  have hcard := card_union_add_card_inter R l.toFinset
  have hle : l.toFinset.card ≤ l.length := List.toFinset_card_le l
  have hinter : (R ∩ l.toFinset).card = 0 := by omega
  have hdis : Disjoint R l.toFinset := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp hinter)
  refine ⟨hdis, ?_⟩
  have hlen : l.length = 2 := by omega
  obtain ⟨i, j, rfl⟩ : ∃ i j, l = [i, j] := by
    rcases l with _ | ⟨i, _ | ⟨j, t⟩⟩ <;> simp_all
  have hne : i ≠ j := by
    intro e
    subst j
    simp at hc
    have h := card_union_le R ({i} : Finset ℕ)
    simp at h
    omega
  have hd : Disjoint ({i} : Finset ℕ) {j} := by simpa using hne
  rcases ho with e | e
  · change op = .and at e
    subst op
    have he : gateSignal ⟨.and, [i, j]⟩ = (fun x => x i && x j) := by
      funext x
      simp [gateSignal, GateOp.eval]
    rw [he]
    simpa [mix] using ReadOnce.node false hd (ReadOnce.leaf i) (ReadOnce.leaf j)
  · change op = .or at e
    subst op
    have he : gateSignal ⟨.or, [i, j]⟩ = (fun x => x i || x j) := by
      funext x
      simp [gateSignal, GateOp.eval]
    rw [he]
    simpa [mix] using ReadOnce.node true hd (ReadOnce.leaf i) (ReadOnce.leaf j)

def Ordered (n : ℕ) (gs : List Gate) : Prop :=
  ∀ j (hj : j < gs.length), ∀ i ∈ gs[j].inputs, i < n + j

theorem ordered_of_readsBack {n : ℕ} {C : Circuit} (h : NestedCover.ReadsBack n C) :
    Ordered n C.gates := by
  intro j hj i hi
  apply h j hj i
  unfold NestedCover.gateAt
  rw [List.getD_eq_getElem _ _ hj]
  exact hi

def vals (w : List Bool) : Val := fun i => w.getD i false

theorem vals_append (w : List Bool) (b : Bool) :
    vals (w ++ [b]) = Function.update (vals w) w.length b := by
  funext i
  by_cases h : i < w.length
  · rw [Function.update_of_ne (by omega)]
    unfold vals
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ h,
      List.getElem_append_left h]
  · by_cases e : i = w.length
    · subst i
      rw [Function.update_self]
      unfold vals
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (by omega)]
      simp
    · rw [Function.update_of_ne e]
      unfold vals
      rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

-- The backwards frontier starts at one output. A gate can grow it by at most one.
-- Equality forces both operands to be fresh, preserving the read-once formula.
theorem extract (gs : List Gate) (n o : ℕ) (hb : Ordered n gs)
    (hm : Monotone2 ⟨gs, o⟩) :
    ∃ S ⊆ range n, ∃ F : Signal,
      Depends S F ∧ Monotone F ∧
      (∀ w : List Bool, w.length = n → F (vals w) = (⟨gs, o⟩ : Circuit).eval w) ∧
      S.card ≤ gs.length + 1 ∧ (S.card = gs.length + 1 → ReadOnce S F) := by
  induction gs generalizing n with
  | nil =>
    by_cases h : o < n
    · refine ⟨{o}, by simpa, fun x => x o, (ReadOnce.leaf o).depends,
        (ReadOnce.leaf o).mono, fun _ _ => rfl, by simp, fun _ => ReadOnce.leaf o⟩
    · refine ⟨∅, empty_subset _, fun _ => false, fun _ _ _ => rfl,
        fun _ _ _ => le_rfl, ?_, by simp, by simp⟩
      intro w hw
      change false = w.getD o false
      exact (List.getD_eq_default _ _ (by omega)).symm
  | cons g gs ih =>
    have hargs : g.inputs.toFinset ⊆ range n := by
      intro i hi
      simpa using hb 0 (by simp) i (List.mem_toFinset.mp hi)
    have htail : Ordered (n+1) gs := by
      intro j hj i hi
      have hh := hb (j+1) (by simpa using hj) i (by simpa using hi)
      omega
    have hgate := hm g (by simp)
    have hop : g.op = .and ∨ g.op = .or := by simpa using hgate.1
    obtain ⟨S, hS, F, hdep, hmono, hval, hcard, htight⟩ :=
      ih (n+1) htail (fun a ha => hm a (List.mem_cons_of_mem _ ha))
    have htailval (w : List Bool) (hw : w.length = n) :
        F (Function.update (vals w) n (gateSignal g (vals w))) =
          (⟨g :: gs, o⟩ : Circuit).eval w := by
      have ev := hval (w ++ [gateSignal g (vals w)]) (by simp [hw])
      rw [vals_append, hw] at ev
      exact ev
    by_cases hk : n ∈ S
    · let R := S.erase n
      let A := g.inputs.toFinset
      let G := gateSignal g
      have hR : R ⊆ range n := by
        intro i hi
        have hh := mem_erase.mp hi
        have hh' := mem_range.mp (hS hh.2)
        exact mem_range.mpr (by omega)
      have hr := card_erase_add_one hk
      have hu := card_union_le R A
      have ha : A.card ≤ 2 := (List.toFinset_card_le _).trans hgate.2
      change R.card + 1 = S.card at hr
      refine ⟨R ∪ A, union_subset hR hargs, fun x => F (Function.update x n (G x)),
        ?_, ?_, htailval, ?_, ?_⟩
      · intro x y he
        apply hdep
        intro i hi
        by_cases e : i = n
        · subst i
          simp only [Function.update_self]
          exact gate_depends g x y (fun j hj => he j (mem_union_right _ hj))
        · simp only [Function.update_of_ne e]
          exact he i (mem_union_left _ (mem_erase.mpr ⟨e, hi⟩))
      · intro x y he
        apply hmono
        intro i
        by_cases e : i = n
        · subst i
          simp only [Function.update_self]
          exact gate_mono hop he
        · simpa only [Function.update_of_ne e] using he i
      · simp only [List.length_cons]
        omega
      · intro eq
        simp only [List.length_cons] at eq
        have hEq : S.card = gs.length + 1 := by omega
        have hFull : (R ∪ A).card = R.card + 2 := by omega
        obtain ⟨hd, hG⟩ := tight_gate hop hgate.2 hFull
        exact (htight hEq).replace hG hk hd
    · have hSn : S ⊆ range n := by
        intro i hi
        have hi' := mem_range.mp (hS hi)
        have hne : i ≠ n := fun e => hk (e ▸ hi)
        exact mem_range.mpr (by omega)
      refine ⟨S, hSn, F, hdep, hmono, ?_, ?_, ?_⟩
      · intro w hw
        rw [← htailval w hw]
        exact (hdep _ _ (update_agree hk _ _)).symm
      · simp only [List.length_cons]; omega
      · simp only [List.length_cons]; omega

def ones (s : Finset ℕ) : Val := fun i => decide (i ∈ s)

theorem ones_mono {s t : Finset ℕ} (h : s ⊆ t) : ones s ≤ ones t := by
  intro i
  exact Bool.le_iff_imp.mpr (by simpa [ones] using fun hi : i ∈ s => h hi)

theorem drop_unused {S : Finset ℕ} {F : Signal} (hF : Depends S F) {a : ℕ}
    (ha : a ∉ S) (s : Finset ℕ) : F (ones (insert a s)) = F (ones s) := by
  apply hF
  intro i hi
  have hne : i ≠ a := fun e => ha (e ▸ hi)
  simp [ones, hne]

theorem swap_pair (a b : ℕ) : ({a,b} : Finset ℕ) = {b,a} := by
  ext i
  simp only [mem_insert, mem_singleton]
  exact or_comm

theorem omit_right {S : Finset ℕ} {F : Signal} (hF : Depends S F) {a b : ℕ}
    (hb : b ∉ S) : F (ones {a, b}) = F (ones {a}) := by
  rw [swap_pair a b]
  exact drop_unused hF hb _

theorem meet_support {S : Finset ℕ} {F : Signal} (hF : Depends S F)
    (h0 : F (ones ∅) = false) {a b : ℕ} (hab : F (ones {a, b}) = true) :
    a ∈ S ∨ b ∈ S := by
  by_contra h
  push Not at h
  have hs : F (ones {b}) = F (ones ∅) := by simpa using drop_unused hF h.2 ∅
  rw [drop_unused hF h.1, hs, h0] at hab
  contradiction

theorem pair_ge {F : Signal} (h : Monotone F) {a b : ℕ} (ha : F (ones {a}) = true) :
    F (ones {a,b}) = true :=
  Bool.le_iff_imp.mp (h (ones_mono (by simp))) ha

theorem pair_ge_right {F : Signal} (h : Monotone F) {a b : ℕ} (hb : F (ones {b}) = true) :
    F (ones {a,b}) = true :=
  Bool.le_iff_imp.mp (h (ones_mono (by simp))) hb

def Square (F : Signal) : Prop :=
  ∀ a b c d : ℕ,
    F (ones {a}) = false → F (ones {b}) = false →
    F (ones {c}) = false → F (ones {d}) = false →
    F (ones {a,b}) = true → F (ones {b,c}) = true → F (ones {c,d}) = true →
    F (ones {a,d}) = true

theorem square_or {S T : Finset ℕ} {F G : Signal} (hd : Disjoint S T)
    (hF : Depends S F) (hG : Depends T G) (ihF : Square F) (ihG : Square G) :
    Square (fun x => F x || G x) := by
  intro a b c d ha hb hc hD hab hbc hcd
  simp only [Bool.or_eq_false_iff] at ha hb hc hD
  simp only [Bool.or_eq_true_iff] at hab hbc hcd ⊢
  have both {U : Finset ℕ} {H : Signal} (hr : Depends U H) {x y : ℕ}
      (hx : H (ones {x}) = false) (hy : H (ones {y}) = false)
      (hxy : H (ones {x,y}) = true) : x ∈ U ∧ y ∈ U := by
    constructor
    · by_contra hn
      rw [drop_unused hr hn, hy] at hxy
      contradiction
    · by_contra hn
      rw [omit_right hr hn, hx] at hxy
      contradiction
  have side (x y : ℕ) (hx : F (ones {x}) = false ∧ G (ones {x}) = false)
      (hy : F (ones {y}) = false ∧ G (ones {y}) = false)
      (hp : F (ones {x,y}) = true ∨ G (ones {x,y}) = true) :
      (F (ones {x,y}) = true ∧ x ∈ S ∧ y ∈ S) ∨
      (G (ones {x,y}) = true ∧ x ∈ T ∧ y ∈ T) :=
    hp.elim (fun h => Or.inl ⟨h, both hF hx.1 hy.1 h⟩)
      (fun h => Or.inr ⟨h, both hG hx.2 hy.2 h⟩)
  have apart {x : ℕ} (hx : x ∈ S) (hy : x ∈ T) : False := disjoint_left.mp hd hx hy
  rcases side a b ha hb hab with ab | ab <;>
    rcases side b c hb hc hbc with bc | bc <;>
    rcases side c d hc hD hcd with cd | cd
  · exact Or.inl (ihF a b c d ha.1 hb.1 hc.1 hD.1 ab.1 bc.1 cd.1)
  · exact (apart bc.2.2 cd.2.1).elim
  · exact (apart ab.2.2 bc.2.1).elim
  · exact (apart ab.2.2 bc.2.1).elim
  · exact (apart bc.2.1 ab.2.2).elim
  · exact (apart bc.2.1 ab.2.2).elim
  · exact (apart cd.2.1 bc.2.2).elim
  · exact Or.inr (ihG a b c d ha.2 hb.2 hc.2 hD.2 ab.1 bc.1 cd.1)

theorem true_at_empty {F : Signal} (hF : Monotone F) (h0 : F (ones ∅) = true) :
    ∀ x, F x = true := by
  intro x
  apply Bool.le_iff_imp.mp (hF ?_) h0
  intro i
  simp [ones]

theorem square_and {S T : Finset ℕ} {F G : Signal} (hd : Disjoint S T)
    (hF : Depends S F) (hG : Depends T G) (mF : Monotone F) (mG : Monotone G)
    (ihF : Square F) (ihG : Square G) : Square (fun x => F x && G x) := by
  cases ef : F (ones ∅) with
  | true => simpa only [true_at_empty mF ef, Bool.true_and] using ihG
  | false =>
    cases eg : G (ones ∅) with
    | true => simpa only [true_at_empty mG eg, Bool.and_true] using ihF
    | false =>
      intro a b c d _ _ _ _ hab hbc hcd
      simp only [Bool.and_eq_true_iff] at hab hbc hcd ⊢
      have apart {x : ℕ} (hx : x ∈ S) (hy : x ∈ T) : False := disjoint_left.mp hd hx hy
      have side {x y : ℕ} (h : F (ones {x,y}) = true ∧ G (ones {x,y}) = true) :
          (x ∈ S ∧ y ∈ T ∧ F (ones {x}) = true ∧ G (ones {y}) = true) ∨
          (x ∈ T ∧ y ∈ S ∧ G (ones {x}) = true ∧ F (ones {y}) = true) := by
        rcases meet_support hF ef h.1 with hx | hy <;>
          rcases meet_support hG eg h.2 with hx' | hy'
        · exact (apart hx hx').elim
        · exact Or.inl ⟨hx, hy', (omit_right hF (fun hy => apart hy hy')).symm.trans h.1,
            (drop_unused hG (fun hx' => apart hx hx') _).symm.trans h.2⟩
        · exact Or.inr ⟨hx', hy, (omit_right hG (apart hy)).symm.trans h.2,
            (drop_unused hF (fun hx => apart hx hx') _).symm.trans h.1⟩
        · exact (apart hy hy').elim
      rcases side hab with ab | ab <;> rcases side hbc with bc | bc <;>
        rcases side hcd with cd | cd
      · exact (apart bc.1 ab.2.1).elim
      · exact (apart bc.1 ab.2.1).elim
      · exact ⟨pair_ge mF ab.2.2.1, pair_ge_right mG cd.2.2.2⟩
      · exact (apart bc.2.1 cd.1).elim
      · exact (apart cd.1 bc.2.1).elim
      · exact ⟨pair_ge_right mF cd.2.2.2, pair_ge mG ab.2.2.1⟩
      · exact (apart ab.2.1 bc.1).elim
      · exact (apart ab.2.1 bc.1).elim

-- With no true singleton, the true pairs of a read-once formula close this path.
theorem ReadOnce.square {S F} (h : ReadOnce S F) : Square F := by
  induction h with
  | leaf i =>
    intro a b c d ha hb _ _ hab _
    simp [ones] at ha hb hab
    tauto
  | node op hd hF hG ihF ihG =>
    cases op
    · exact square_and hd hF.depends hG.depends hF.mono hG.mono ihF ihG
    · exact square_or hd hF.depends hG.depends ihF ihG

def adj (i j : Fin 5) : Bool := Nat.testBit 15830113 (5 * i.val + j.val)

theorem oneEach_length (i j : Fin 5) : (oneEach i j).length = 10 := by
  simp [oneEach]

theorem oneEach_vals (i j : Fin 5) : vals (oneEach i j) = ones {i.val, 5+j.val} := by
  have bounded : ∀ (a b : Fin 5) (k : Fin 10),
      vals (oneEach a b) k.val = ones {a.val, 5+b.val} k.val := by decide
  funext k
  by_cases hk : k < 10
  · exact bounded i j ⟨k,hk⟩
  · have ha : k ≠ i.val := by have := i.isLt; omega
    have hb : k ≠ 5 + j.val := by have := j.isLt; omega
    have e : vals (oneEach i j) k = false :=
      List.getD_eq_default _ _ (by rw [oneEach_length i j]; omega)
    rw [e]
    simp [ones, ha, hb]

theorem must_use {S : Finset ℕ} {F : Signal} (hF : Depends S F) (mF : Monotone F)
    {k : ℕ} {P N : Finset ℕ} (hp : F (ones P) = true) (hn : F (ones N) = false)
    (h : P.erase k ⊆ N) : k ∈ S := by
  by_contra hk
  have hSame : F (ones P) = F (ones (P.erase k)) := by
    apply hF
    intro i hi
    have hne : i ≠ k := fun e => hk (e ▸ hi)
    simp [ones, hne]
  have ht := Bool.le_iff_imp.mp (mF (ones_mono h)) (hSame ▸ hp)
  rw [hn] at ht
  contradiction

theorem forced_inputs {S : Finset ℕ} {F : Signal} (hF : Depends S F) (mF : Monotone F)
    (h : ∀ i j : Fin 5, F (ones {i.val, 5+j.val}) = adj i j) : 8 ≤ S.card := by
  let K : Finset ℕ := {1,2,3,4,5,6,7,8}
  have hc : K.card = 8 := by decide
  rw [← hc]
  apply card_le_card
  intro k hk
  simp only [K, mem_insert, mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact must_use hF mF (h 1 1) (h 0 1) (by decide)
  · exact must_use hF mF (h 2 1) (h 0 1) (by decide)
  · exact must_use hF mF (h 3 1) (h 0 1) (by decide)
  · exact must_use hF mF (h 4 1) (h 0 1) (by decide)
  · exact must_use hF mF (h 0 0) (h 0 4) (by decide)
  · exact must_use hF mF (h 1 1) (h 1 4) (by decide)
  · exact must_use hF mF (h 4 2) (h 4 4) (by decide)
  · exact must_use hF mF (h 4 3) (h 4 4) (by decide)

theorem impossible_formula {S : Finset ℕ} {F : Signal} (hF : ReadOnce S F)
    (h : ∀ i j : Fin 5, F (ones {i.val, 5+j.val}) = adj i j) : False := by
  have hsingle {x : ℕ} {N : Finset ℕ} (hx : x ∈ N) (hn : F (ones N) = false) :
      F (ones {x}) = false := by
    have hh : F (ones {x}) ≤ F (ones N) := hF.mono (ones_mono (by simpa using hx))
    cases e : F (ones {x}) with
    | false => rfl
    | true =>
      have hh' := Bool.le_iff_imp.mp hh e
      rw [hn] at hh'
      contradiction
  have ha : F (ones {1}) = false := hsingle (by decide) (h 1 4)
  have hb : F (ones {6}) = false := hsingle (by decide) (h 0 1)
  have hc : F (ones {4}) = false := hsingle (by decide) (h 4 4)
  have hd : F (ones {7}) = false := hsingle (by decide) (h 0 2)
  have hab : F (ones {1,6}) = true := h 1 1
  have hbc : F (ones {6,4}) = true := by rw [swap_pair 6 4]; exact h 4 1
  have hcd : F (ones {4,7}) = true := h 4 2
  have had : F (ones {1,7}) = false := h 1 2
  have ht := hF.square 1 6 4 7 ha hb hc hd hab hbc hcd
  rw [had] at ht
  contradiction

theorem noCircuit (C : Circuit) (hm : Monotone2 C) (hb : NestedCover.ReadsBack 10 C)
    (hs : C.size ≤ 7) (hr : Represents adj C) : False := by
  obtain ⟨gs, o⟩ := C
  obtain ⟨S, _, F, hF, mF, hv, hc, ht⟩ := extract gs 10 o (ordered_of_readsBack hb) hm
  have hh (i j : Fin 5) : F (ones {i.val, 5+j.val}) = adj i j := by
    rw [← oneEach_vals]
    exact (hv _ (oneEach_length i j)).trans (hr i j)
  have hk := forced_inputs hF mF hh
  change gs.length ≤ 7 at hs
  exact impossible_formula (ht (by omega)) hh

end PEqualNP.Outside.L_meta_63331

theorem PEqualNP.Outside.L_meta_63331 :
    ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 7 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15830113 (5 * i.val + j.val)) C) := by
  rintro ⟨C, hm, hb, hs, hr⟩
  exact PEqualNP.Outside.L_meta_63331.noCircuit C hm hb hs hr

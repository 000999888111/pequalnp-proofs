import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_137559_aux

open PEqualNP.AndCount PEqualNP.AndCount.AndCountCircuit

theorem side_congr {n k : ℕ} (U B : Finset (Fin n)) (F : Finset (Fin k)) (i : Fin k)
    (f g : Fin k → Bool) (h : ∀ j, j < i → f j = g j) :
    sideTrue U B F i f = sideTrue U B F i g := by
  unfold sideTrue
  have e : (∃ j ∈ F, j < i ∧ f j = true) ↔ (∃ j ∈ F, j < i ∧ g j = true) :=
    ⟨fun ⟨j, hj, hji, hv⟩ => ⟨j, hj, hji, (h j hji) ▸ hv⟩,
     fun ⟨j, hj, hji, hv⟩ => ⟨j, hj, hji, (h j hji).symm ▸ hv⟩⟩
  exact decide_eq_decide.mpr (or_congr Iff.rfl e)

theorem fuel_stable {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n)) :
    ∀ d (i : Fin C.size), i.val < d → C.gateValFuel U (d + 1) i = C.gateValFuel U d i := by
  intro d
  induction d with
  | zero => intro i h; exact absurd h (Nat.not_lt_zero _)
  | succ d ih =>
    intro i hi
    have h : ∀ j, j < i → C.gateValFuel U (d + 1) j = C.gateValFuel U d j :=
      fun j hj => ih j (by have := Fin.lt_def.mp hj; omega)
    rw [gateValFuel, gateValFuel]
    rw [side_congr U (C.leftVars i) (C.leftGates i) i _ _ h,
      side_congr U (C.rightVars i) (C.rightGates i) i _ _ h]

theorem fuel_eq {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n)) (i : Fin C.size) :
    ∀ d, i.val < d → C.gateValFuel U d i = C.gateValFuel U (i.val + 1) i := by
  intro d hd
  induction d with
  | zero => omega
  | succ d ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hd with h | h
    · rw [fuel_stable C U d i h, ih h]
    · rw [h]

theorem gateVal_eq {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n)) (i : Fin C.size) :
    C.gateVal U i = (sideTrue U (C.leftVars i) (C.leftGates i) i (C.gateVal U) &&
      sideTrue U (C.rightVars i) (C.rightGates i) i (C.gateVal U)) := by
  have h : ∀ j, j < i → C.gateValFuel U i.val j = C.gateVal U j := by
    intro j hj
    have hj' := Fin.lt_def.mp hj
    unfold gateVal
    rw [fuel_eq C U j i.val hj', fuel_eq C U j C.size j.isLt]
  have e : C.gateVal U i = C.gateValFuel U (i.val + 1) i := fuel_eq C U i C.size i.isLt
  rw [e, gateValFuel]
  rw [side_congr U (C.leftVars i) (C.leftGates i) i _ _ h,
    side_congr U (C.rightVars i) (C.rightGates i) i _ _ h]

theorem merge {n : ℕ} (C : AndCountCircuit n) (I J U : Finset (Fin n)) (hU : U ⊆ I ∪ J)
    (hs : ∀ i, sideTrue I (C.leftVars i) (C.leftGates i) i (C.gateVal I) =
      sideTrue J (C.leftVars i) (C.leftGates i) i (C.gateVal J)) :
    C.eval U = true → C.eval I = true ∨ C.eval J = true := by
  have side : ∀ (i : Fin C.size) (B : Finset (Fin n)) (F : Finset (Fin C.size)),
      (∀ j, j < i → C.gateVal U j = true → C.gateVal I j = true ∨ C.gateVal J j = true) →
      sideTrue U B F i (C.gateVal U) = true →
      sideTrue I B F i (C.gateVal I) = true ∨ sideTrue J B F i (C.gateVal J) = true := by
    intro i B F ih h
    simp only [sideTrue, decide_eq_true_eq] at h ⊢
    rcases h with ⟨v, hv, hu⟩ | ⟨j, hj, hji, ht⟩
    · rcases Finset.mem_union.mp (hU hu) with h | h
      · exact Or.inl (Or.inl ⟨v, hv, h⟩)
      · exact Or.inr (Or.inl ⟨v, hv, h⟩)
    · rcases ih j hji ht with h | h
      · exact Or.inl (Or.inr ⟨j, hj, hji, h⟩)
      · exact Or.inr (Or.inr ⟨j, hj, hji, h⟩)
  have gate : ∀ m (i : Fin C.size), i.val < m →
      C.gateVal U i = true → C.gateVal I i = true ∨ C.gateVal J i = true := by
    intro m
    induction m with
    | zero => intro i h; omega
    | succ m ih =>
      intro i hi ht
      have ih' : ∀ j, j < i → C.gateVal U j = true → C.gateVal I j = true ∨ C.gateVal J j = true :=
        fun j hj => ih j (by have := Fin.lt_def.mp hj; omega)
      rw [gateVal_eq, Bool.and_eq_true] at ht
      have hl := side i _ _ ih' ht.1
      have hr := side i _ _ ih' ht.2
      rw [gateVal_eq C I, gateVal_eq C J, Bool.and_eq_true, Bool.and_eq_true]
      rw [hs i] at hl ⊢
      tauto
  intro h
  simp only [eval, decide_eq_true_eq] at h ⊢
  rcases h with ⟨w, hw, hwU⟩ | ⟨i, hi, hiU⟩
  · rcases Finset.mem_union.mp (hU hwU) with h | h
    · exact Or.inl (Or.inl ⟨w, hw, h⟩)
    · exact Or.inr (Or.inl ⟨w, hw, h⟩)
  · rcases gate _ i i.isLt hiU with h | h
    · exact Or.inl (Or.inr ⟨i, hi, h⟩)
    · exact Or.inr (Or.inr ⟨i, hi, h⟩)

theorem fool {n K N : ℕ} (C : AndCountCircuit n) (rows : Fin K → Finset (Fin n)) (hK : 2 ^ N < K)
    (small : C.size ≤ N) (fls : ∀ i, C.eval (rows i) = false)
    (tru : ∀ i u, u ∉ rows i → C.eval (insert u (rows i)) = true)
    (diff : ∀ i j, i ≠ j → ∃ u ∈ rows i, u ∉ rows j) : False := by
  let code : Fin K → (Fin C.size → Bool) := fun i g =>
    sideTrue (rows i) (C.leftVars g) (C.leftGates g) g (C.gateVal (rows i))
  have inj : Function.Injective code := by
    intro i j e
    by_contra ne
    obtain ⟨v, hvi, hvj⟩ := diff i j ne
    have hsub : insert v (rows j) ⊆ rows i ∪ rows j :=
      Finset.insert_subset (Finset.mem_union_left _ hvi) Finset.subset_union_right
    rcases merge C _ _ _ hsub (fun g => congrFun e g) (tru j v hvj) with h | h
    · rw [fls i] at h; exact Bool.false_ne_true h
    · rw [fls j] at h; exact Bool.false_ne_true h
  have hc := Fintype.card_le_of_injective code inj
  simp only [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool] at hc
  have hp : 2 ^ C.size ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) small
  omega

def rel : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6)

def rows (i : Fin 9) : Finset (Fin 8) :=
  Finset.univ.filter (fun v : Fin 8 => (([11, 14, 17, 20, 42, 48, 67, 70, 129] : List ℕ).getD i.val 0).testBit v.val)

set_option synthInstance.maxSize 100000 in
set_option maxRecDepth 16000 in
instance relDec : DecidableRel rel := fun a b => by unfold rel; infer_instance

set_option maxRecDepth 16000 in
theorem rows_mis : ∀ i : Fin 9, (∀ a ∈ rows i, ∀ b ∈ rows i, ¬ rel a b) ∧
    (∀ u : Fin 8, u ∉ rows i → ∃ a ∈ rows i, rel u a) := by decide

theorem rows_diff : ∀ i j : Fin 9, i ≠ j → ∃ u ∈ rows i, u ∉ rows j := by decide +kernel

end PEqualNP.Outside.L_meta_137559_aux

set_option synthInstance.maxSize 100000 in
set_option maxRecDepth 16000 in
theorem PEqualNP.Outside.L_meta_137559 : ¬ (let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6); ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 3 ∧ ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true) := by
  rintro ⟨C, _, small, sep⟩
  exact PEqualNP.Outside.L_meta_137559_aux.fool C PEqualNP.Outside.L_meta_137559_aux.rows (by norm_num) small
    (fun i => (sep _ (PEqualNP.Outside.L_meta_137559_aux.rows_mis i)).1) (fun i u hu => (sep _ (PEqualNP.Outside.L_meta_137559_aux.rows_mis i)).2 u hu)
    PEqualNP.Outside.L_meta_137559_aux.rows_diff

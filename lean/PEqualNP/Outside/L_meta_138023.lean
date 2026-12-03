import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_138023_aux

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

def selSide {n : ℕ} (C : AndCountCircuit n) (s : Fin C.size → Bool) (U : Finset (Fin n)) (i : Fin C.size) : Bool :=
  bif s i then sideTrue U (C.leftVars i) (C.leftGates i) i (C.gateVal U)
  else sideTrue U (C.rightVars i) (C.rightGates i) i (C.gateVal U)

theorem merge2 {n : ℕ} (C : AndCountCircuit n) (s : Fin C.size → Bool) (I J U : Finset (Fin n)) (hU : U ⊆ I ∪ J)
    (hs : ∀ i, selSide C s I i = selSide C s J i) :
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
      have hsi := hs i
      unfold selSide at hsi
      cases hb : s i
      · rw [hb, Bool.cond_false, Bool.cond_false] at hsi
        rw [hsi] at hr ⊢
        tauto
      · rw [hb, Bool.cond_true, Bool.cond_true] at hsi
        rw [hsi] at hl ⊢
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

theorem side_insert {n k : ℕ} (v : Fin n) (I B : Finset (Fin n)) (F : Finset (Fin k)) (i : Fin k)
    (f : Fin k → Bool) (hv : v ∉ B) : sideTrue (insert v I) B F i f = sideTrue I B F i f := by
  unfold sideTrue
  have e : (∃ w ∈ B, w ∈ insert v I) ↔ (∃ w ∈ B, w ∈ I) := by
    constructor
    · rintro ⟨w, hw, hwI⟩
      rcases Finset.mem_insert.mp hwI with h | h
      · exact absurd (h ▸ hw) hv
      · exact ⟨w, hw, h⟩
    · rintro ⟨w, hw, h⟩
      exact ⟨w, hw, Finset.mem_insert_of_mem h⟩
  exact decide_eq_decide.mpr (or_congr e Iff.rfl)

theorem gate_unused {n : ℕ} (C : AndCountCircuit n) (v : Fin n) (I : Finset (Fin n))
    (hv : ∀ i, v ∉ C.leftVars i ∧ v ∉ C.rightVars i) :
    ∀ m (i : Fin C.size), i.val < m → C.gateVal (insert v I) i = C.gateVal I i := by
  intro m
  induction m with
  | zero => intro i h; omega
  | succ m ih =>
    intro i hi
    have h : ∀ j, j < i → C.gateVal (insert v I) j = C.gateVal I j :=
      fun j hj => ih j (by have := Fin.lt_def.mp hj; omega)
    rw [gateVal_eq C (insert v I), gateVal_eq C I,
      side_congr (insert v I) (C.leftVars i) (C.leftGates i) i _ _ h,
      side_congr (insert v I) (C.rightVars i) (C.rightGates i) i _ _ h,
      side_insert v I _ _ i _ (hv i).1, side_insert v I _ _ i _ (hv i).2]

theorem eval_unused {n : ℕ} (C : AndCountCircuit n) (v : Fin n) (I : Finset (Fin n))
    (hv : ∀ i, v ∉ C.leftVars i ∧ v ∉ C.rightVars i) (ho : v ∉ C.outVars) :
    C.eval (insert v I) = C.eval I := by
  unfold eval
  have e1 : (∃ w ∈ C.outVars, w ∈ insert v I) ↔ (∃ w ∈ C.outVars, w ∈ I) := by
    constructor
    · rintro ⟨w, hw, hwI⟩
      rcases Finset.mem_insert.mp hwI with h | h
      · exact absurd (h ▸ hw) ho
      · exact ⟨w, hw, h⟩
    · rintro ⟨w, hw, h⟩
      exact ⟨w, hw, Finset.mem_insert_of_mem h⟩
  have e2 : (∃ j ∈ C.outGates, C.gateVal (insert v I) j = true) ↔ (∃ j ∈ C.outGates, C.gateVal I j = true) := by
    constructor
    · rintro ⟨j, hj, h⟩
      exact ⟨j, hj, (gate_unused C v I hv _ j j.isLt) ▸ h⟩
    · rintro ⟨j, hj, h⟩
      exact ⟨j, hj, (gate_unused C v I hv _ j j.isLt).symm ▸ h⟩
  exact decide_eq_decide.mpr (or_congr e1 e2)

theorem vert {n K N : ℕ} (C : AndCountCircuit n) (v : Fin n) (rows : Fin K → Finset (Fin n)) (J : Finset (Fin n))
    (hK : 2 ^ (N - 1) < K) (small : C.size ≤ N) (hv : ∀ k, v ∈ rows k)
    (fls : ∀ k, C.eval (rows k) = false)
    (tru : ∀ k u, u ∉ rows k → C.eval (insert u (rows k)) = true)
    (diff : ∀ k l, k ≠ l → ∃ u ∈ rows k, u ∉ rows l)
    (_hJv : v ∉ J) (hJf : C.eval J = false) (hJt : C.eval (insert v J) = true) : False := by
  have k0 : Fin K := ⟨0, by have := Nat.one_le_two_pow (n := N - 1); omega⟩
  have ho : v ∉ C.outVars := by
    intro h
    have : C.eval (rows k0) = true := by
      simp only [eval, decide_eq_true_eq]; exact Or.inl ⟨v, h, hv k0⟩
    rw [fls k0] at this; exact Bool.false_ne_true this
  have used : ∃ g, v ∈ C.leftVars g ∨ v ∈ C.rightVars g := by
    by_contra hn
    have hn' : ∀ i, v ∉ C.leftVars i ∧ v ∉ C.rightVars i :=
      fun i => ⟨fun h => hn ⟨i, Or.inl h⟩, fun h => hn ⟨i, Or.inr h⟩⟩
    have := eval_unused C v J hn' ho
    rw [hJt, hJf] at this; exact absurd this (by decide)
  obtain ⟨g, hg⟩ := used
  let s : Fin C.size → Bool := fun i => decide (v ∈ C.leftVars i)
  have fix : ∀ k, selSide C s (rows k) g = true := by
    intro k
    unfold selSide sideTrue
    by_cases hl : v ∈ C.leftVars g
    · have : s g = true := decide_eq_true hl
      rw [this, Bool.cond_true]; exact decide_eq_true (Or.inl ⟨v, hl, hv k⟩)
    · have : ¬ s g = true := fun h => hl (of_decide_eq_true h)
      rw [Bool.not_eq_true] at this
      rw [this, Bool.cond_false]
      exact decide_eq_true (Or.inl ⟨v, hg.resolve_left hl, hv k⟩)
  let code : Fin K → ({j : Fin C.size // j ≠ g} → Bool) := fun k j => selSide C s (rows k) j.1
  have inj : Function.Injective code := by
    intro k l e
    by_contra ne
    obtain ⟨u, hui, huj⟩ := diff k l ne
    have hsub : insert u (rows l) ⊆ rows k ∪ rows l :=
      Finset.insert_subset (Finset.mem_union_left _ hui) Finset.subset_union_right
    have hs : ∀ i, selSide C s (rows k) i = selSide C s (rows l) i := by
      intro i
      by_cases hi : i = g
      · rw [hi, fix k, fix l]
      · exact congrFun e ⟨i, hi⟩
    rcases merge2 C s _ _ _ hsub hs (tru l u huj) with h | h
    · rw [fls k] at h; exact Bool.false_ne_true h
    · rw [fls l] at h; exact Bool.false_ne_true h
  have hc := Fintype.card_le_of_injective code inj
  have hsz : Fintype.card {j : Fin C.size // j ≠ g} = C.size - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
  simp only [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, hsz] at hc
  have hp : 2 ^ (C.size - 1) ≤ 2 ^ (N - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

def rel : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6)

def rows (i : Fin 6) : Finset (Fin 8) :=
  Finset.univ.filter (fun v : Fin 8 => (([11, 21, 25, 35, 37, 66] : List ℕ).getD i.val 0).testBit v.val)

set_option synthInstance.maxSize 100000 in
set_option maxRecDepth 16000 in
instance relDec : DecidableRel rel := fun a b => by unfold rel; infer_instance

set_option maxRecDepth 16000 in
theorem rows_mis : ∀ i : Fin 6, (∀ a ∈ rows i, ∀ b ∈ rows i, ¬ rel a b) ∧
    (∀ u : Fin 8, u ∉ rows i → ∃ a ∈ rows i, rel u a) := by decide

theorem rows_diff : ∀ i j : Fin 5, i ≠ j → ∃ u ∈ rows i.castSucc, u ∉ rows j.castSucc := by decide +kernel

theorem rows_v : ∀ i : Fin 5, (0 : Fin 8) ∈ rows i.castSucc := by decide +kernel

theorem last_v : (0 : Fin 8) ∉ rows (Fin.last 5) := by decide +kernel

end PEqualNP.Outside.L_meta_138023_aux

set_option synthInstance.maxSize 100000 in
set_option maxRecDepth 16000 in
theorem PEqualNP.Outside.L_meta_138023 : ¬ (let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6); ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 3 ∧ ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true) := by
  rintro ⟨C, _, small, sep⟩
  have hs := fun i => sep _ (PEqualNP.Outside.L_meta_138023_aux.rows_mis i)
  exact PEqualNP.Outside.L_meta_138023_aux.vert (N := 3) C 0 (fun i => PEqualNP.Outside.L_meta_138023_aux.rows i.castSucc) (PEqualNP.Outside.L_meta_138023_aux.rows (Fin.last 5)) (by norm_num) small
    PEqualNP.Outside.L_meta_138023_aux.rows_v (fun i => (hs i.castSucc).1) (fun i u hu => (hs i.castSucc).2 u hu) PEqualNP.Outside.L_meta_138023_aux.rows_diff
    PEqualNP.Outside.L_meta_138023_aux.last_v (hs (Fin.last 5)).1 ((hs (Fin.last 5)).2 _ PEqualNP.Outside.L_meta_138023_aux.last_v)

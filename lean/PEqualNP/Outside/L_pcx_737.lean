import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Finset.SymmDiff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace PEqualNP.Outside.L_pcx_737

open scoped BigOperators symmDiff
open Finset Matrix

private def phaseInt {I : Type*} [Fintype I] [DecidableEq I]
    (M : Finset (I × I)) (π : Equiv.Perm I) : ℤ :=
  ∏ i, if (i, π i) ∈ M then -1 else 1

private def board {I : Type*} [DecidableEq I] (H : Finset (I × I))
    (w : I × I → ℚ) : Matrix I I ℚ :=
  fun i j => if (i,j) ∈ H then w (i,j) else 0

private def masked {I : Type*} [DecidableEq I] (M : Finset (I × I))
    (A : Matrix I I ℚ) : Matrix I I ℚ :=
  fun i j => if (i,j) ∈ M then -A i j else A i j

private lemma phase_values {I : Type*} [Fintype I] [DecidableEq I]
    (M : Finset (I × I)) (π : Equiv.Perm I) :
    phaseInt M π = 1 ∨ phaseInt M π = -1 := by
  unfold phaseInt
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    rcases ih with h | h <;> by_cases hm : (i, π i) ∈ M <;> simp [h, hm]

private lemma phase_diff {I : Type*} [Fintype I] [DecidableEq I]
    (M N : Finset (I × I)) (π : Equiv.Perm I) :
    phaseInt (M ∆ N) π = phaseInt M π * phaseInt N π := by
  unfold phaseInt
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hM : (i, π i) ∈ M <;> by_cases hN : (i, π i) ∈ N <;>
    simp [Finset.mem_symmDiff, hM, hN]

private lemma phase_empty {I : Type*} [Fintype I] [DecidableEq I] (π : Equiv.Perm I) :
    phaseInt ∅ π = 1 := by simp [phaseInt]

private lemma perm_rows {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℚ) :
    A.permanent = ∑ π : Equiv.Perm I, ∏ i, A i (π i) := by
  rw [← Matrix.permanent_transpose A]
  rfl

private lemma det_rows {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℚ) :
    A.det = ∑ π : Equiv.Perm I, ((Equiv.Perm.sign π : ℤ) : ℚ) * ∏ i, A i (π i) := by
  rw [← Matrix.det_transpose A, Matrix.det_apply']
  rfl

private lemma prod_masked {I : Type*} [Fintype I] [DecidableEq I]
    (M : Finset (I × I)) (A : Matrix I I ℚ) (π : Equiv.Perm I) :
    (∏ i, masked M A i (π i)) = (phaseInt M π : ℚ) * ∏ i, A i (π i) := by
  simp only [phaseInt, Int.cast_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : (i, π i) ∈ M <;> simp [masked, h]

private def selMask {I : Type*} {g : ℕ} [DecidableEq I]
    (U V : Fin g → Finset (I × I)) (a : Fin g) (k : Fin 4) : Finset (I × I) :=
  if k = 0 then ∅ else if k = 1 then U a else if k = 2 then V a else U a ∆ V a

private def boolSign (flip : Bool) : ℤ := if flip then -1 else 1

private lemma boolSign_xor (f h : Bool) : boolSign (xor f h) = boolSign f * boolSign h := by
  cases f <;> cases h <;> decide

private lemma boolSign_sq (f : Bool) : boolSign f * boolSign f = 1 := by
  cases f <;> decide

private lemma corr_sq (x y : ℤ) :
    (if x = -1 ∧ y = -1 then -1 else 1 : ℤ) *
      (if x = -1 ∧ y = -1 then -1 else 1) = 1 := by
  split <;> decide

private lemma corr_expand {I : Type*} {g : ℕ} [Fintype I] [DecidableEq I]
    (U V : Fin g → Finset (I × I)) (a : Fin g) (π : Equiv.Perm I) :
    (∑ k : Fin 4, boolSign (decide (k = 3)) * phaseInt (selMask U V a k) π) =
      2 * (if phaseInt (U a) π = -1 ∧ phaseInt (V a) π = -1 then -1 else 1) := by
  rw [Fin.sum_univ_four]
  simp [boolSign, selMask, phase_empty, phase_diff]
  rcases phase_values (U a) π with hU | hU <;> rcases phase_values (V a) π with hV | hV <;>
    norm_num [hU, hV]

private lemma gather {I : Type*} {g : ℕ} [Fintype I] [DecidableEq I]
    (U V : Fin g → Finset (I × I)) (s : Finset (Fin g)) :
    ∃ (M : (Fin g → Fin 4) → Finset (I × I)) (q : (Fin g → Fin 4) → Bool),
      ∀ c π, boolSign (q c) * phaseInt (M c) π =
        ∏ a ∈ s, boolSign (decide (c a = 3)) * phaseInt (selMask U V a (c a)) π := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅, fun _ => false, by simp [boolSign, phase_empty]⟩
  | @insert a s ha ih =>
    obtain ⟨M, q, h⟩ := ih
    refine ⟨fun c => selMask U V a (c a) ∆ M c,
      fun c => xor (decide (c a = 3)) (q c), ?_⟩
    intro c π
    rw [Finset.prod_insert ha, boolSign_xor, phase_diff, ← h]
    ring

private lemma expansion (n g : ℕ) (H C₀ : Finset (Fin n × Fin n)) (flip : Bool)
    (U V : Fin g → Finset (Fin n × Fin n))
    (h : ∀ π : Equiv.Perm (Fin n), (∀ i, (i, π i) ∈ H) →
      (Equiv.Perm.sign π : ℤ) = boolSign flip * phaseInt C₀ π *
        ∏ a, if phaseInt (U a) π = -1 ∧ phaseInt (V a) π = -1 then -1 else 1) :
    ∃ (mask : Fin (4^g) → Finset (Fin n × Fin n)) (neg : Fin (4^g) → Bool), ∀ w,
      (2 : ℚ)^g * (board H w).permanent =
        ∑ a, (boolSign (neg a) : ℚ) * (masked (mask a) (board H w)).det := by
  classical
  obtain ⟨M, q, hq⟩ := gather U V Finset.univ
  let e : (Fin g → Fin 4) ≃ Fin (4^g) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_fun])
  refine ⟨fun a => C₀ ∆ M (e.symm a), fun a => xor flip (q (e.symm a)), ?_⟩
  intro w
  rw [← e.sum_comp, perm_rows, Finset.mul_sum]
  simp only [Equiv.symm_apply_apply, det_rows, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro π _
  let t : ℚ := ∏ i, board H w i (π i)
  by_cases hp : ∀ i, (i, π i) ∈ H
  · let c : Fin g → ℤ := fun a =>
      if phaseInt (U a) π = -1 ∧ phaseInt (V a) π = -1 then -1 else 1
    have hh : (Equiv.Perm.sign π : ℤ) = boolSign flip * phaseInt C₀ π * ∏ a, c a := h π hp
    have hs : phaseInt C₀ π * phaseInt C₀ π = 1 := by
      rcases phase_values C₀ π with hc | hc <;> simp [hc]
    have ht : (∏ a, c a) * (∏ a, c a) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one (fun a _ => corr_sq _ _)
    have hsum : (∑ x : Fin g → Fin 4, boolSign (q x) * phaseInt (M x) π) =
        2^g * ∏ a, c a := by
      simp only [hq]
      rw [← Fintype.prod_sum (fun (a : Fin g) (k : Fin 4) =>
        boolSign (decide (k = 3)) * phaseInt (selMask U V a k) π)]
      simp only [corr_expand, c, Finset.prod_mul_distrib, Finset.prod_const, card_univ,
        Fintype.card_fin]
    have key : (∑ x : Fin g → Fin 4, boolSign (xor flip (q x)) *
        ((Equiv.Perm.sign π : ℤ) * phaseInt (C₀ ∆ M x) π)) = 2^g := by
      simp only [boolSign_xor, phase_diff, hh]
      calc
        _ = (boolSign flip * boolSign flip * (phaseInt C₀ π * phaseInt C₀ π) *
              (∏ a, c a)) * ∑ x, boolSign (q x) * phaseInt (M x) π := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro x _
                ring
        _ = 2^g := by
          rw [hsum, boolSign_sq, hs, one_mul, one_mul]
          calc
            _ = 2^g * ((∏ a, c a) * ∏ a, c a) := by ring
            _ = _ := by rw [ht, mul_one]
    simp only [prod_masked]
    have keyQ := congrArg (Int.cast : ℤ → ℚ) key
    push_cast at keyQ
    rw [← keyQ, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    ring
  · obtain ⟨i, hi⟩ := not_forall.mp hp
    have hz : t = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by simp [board, hi])
    dsimp only [t] at hz
    simp only [prod_masked, hz, mul_zero, sum_const_zero]


private def Separates {I J : Type*} (A : Matrix I J ℚ) (k : ℕ) : Prop :=
  ∃ f : I → Fin k → ℚ, ∃ h : J → Fin k → ℚ, ∀ i j, A i j = ∑ a, f i a * h j a

private lemma separates_rank {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    {A : Matrix I J ℚ} {k : ℕ} (h : Separates A k) : A.rank ≤ k := by
  obtain ⟨f, g, h⟩ := h
  let B : Matrix I (Fin k) ℚ := f
  let C : Matrix (Fin k) J ℚ := fun a j => g j a
  have he : A = B * C := Matrix.ext h
  rw [he]
  exact (Matrix.rank_mul_le_left _ _).trans (by simpa using B.rank_le_card_width)

private lemma separates_of_rank {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (A : Matrix I J ℚ) : Separates A A.rank := by
  classical
  let W := Submodule.span ℚ (Set.range A.col)
  let v : J → W := fun j => ⟨A.col j, Submodule.subset_span (Set.mem_range_self j)⟩
  let d : Module.Basis (Fin A.rank) ℚ W :=
    (Module.finBasis ℚ W).reindex (finCongr (Matrix.rank_eq_finrank_span_cols A).symm)
  refine ⟨fun i a => (d a : I → ℚ) i, fun j a => d.repr (v j) a, ?_⟩
  intro i j
  have h := congrArg (fun x : W => (x : I → ℚ) i) (d.sum_repr (v j))
  change (∑ a, d.repr (v j) a • d a : W).val i = A i j at h
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at h
  simpa only [mul_comm] using h.symm

private lemma separates_mono {I J : Type*} {A : Matrix I J ℚ} {k l : ℕ}
    (h : Separates A k) (hle : k ≤ l) : Separates A l := by
  obtain ⟨f, g, h⟩ := h
  let e : Fin k ↪ Fin l := ⟨Fin.castLE hle, Fin.castLE_injective hle⟩
  refine ⟨fun i a => if ha : a.val < k then f i ⟨a.val, ha⟩ else 0,
    fun j a => if ha : a.val < k then g j ⟨a.val, ha⟩ else 0, ?_⟩
  intro i j
  rw [h i j]
  apply Finset.sum_bij_ne_zero (fun a _ _ => e a)
  · simp
  · intro a _ _ b _ _ hab
    exact e.injective hab
  · intro a _ ha
    have hak : a.val < k := by
      by_contra h
      exact ha (by simp [h])
    refine ⟨⟨a.val, hak⟩, Finset.mem_univ _, ?_, rfl⟩
    simpa [hak] using ha
  · intro a _ _
    simp [e, a.isLt]

private lemma separates_scale {I J : Type*} {A : Matrix I J ℚ} {k : ℕ}
    (h : Separates A k) (c : ℚ) : Separates (c • A) k := by
  obtain ⟨f, g, h⟩ := h
  exact ⟨fun i a => c * f i a, g, by simp [h, Finset.mul_sum, mul_assoc]⟩


private lemma separates_fintype {I J D : Type*} [Fintype D] {A : Matrix I J ℚ}
    (f : I → D → ℚ) (g : J → D → ℚ) (h : ∀ i j, A i j = ∑ a, f i a * g j a) :
    Separates A (Fintype.card D) := by
  let e := Fintype.equivFin D
  refine ⟨fun i a => f i (e.symm a), fun j a => g j (e.symm a), ?_⟩
  intro i j
  exact (h i j).trans (e.symm.sum_comp (fun a => f i a * g j a)).symm

private lemma separates_add {I J : Type*} {A B : Matrix I J ℚ} {k l : ℕ}
    (ha : Separates A k) (hb : Separates B l) : Separates (A + B) (k + l) := by
  obtain ⟨f, g, hf⟩ := ha
  obtain ⟨v, w, hv⟩ := hb
  have h := separates_fintype (A := A+B)
    (fun i => Sum.elim (f i) (v i)) (fun j => Sum.elim (g j) (w j)) (by
      intro i j
      rw [Fintype.sum_sum_type]
      simp [Matrix.add_apply, hf, hv])
  simpa using h

private lemma separates_mul_row_col {I J : Type*} {A : Matrix I J ℚ} {k : ℕ}
    (h : Separates A k) (f : I → ℚ) (g : J → ℚ) :
    Separates (fun i j => f i * A i j * g j) k := by
  obtain ⟨u, v, h⟩ := h
  refine ⟨fun i a => f i * u i a, fun j a => v j a * g j, ?_⟩
  intro i j
  change f i * A i j * g j = _
  rw [h, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  ring

private lemma separates_sum {I J D : Type*} [Fintype D] {A : D → Matrix I J ℚ} {k : ℕ}
    (h : ∀ a, Separates (A a) k) : Separates (∑ a, A a) (Fintype.card D * k) := by
  classical
  choose f g hf using h
  have hs := separates_fintype (A := ∑ a, A a) (D := D × Fin k)
    (fun i a => f a.1 i a.2) (fun j a => g a.1 j a.2) (by
      intro i j
      simp [Matrix.sum_apply, Fintype.sum_prod_type, hf])
  simpa using hs

private def edge {I : Type*} [DecidableEq I] (e : I × I) (a : ℚ) : Matrix I I ℚ :=
  Matrix.single e.1 e.2 a

private noncomputable def inner {I : Type*} [Fintype I] [DecidableEq I]
    (B : Matrix I I ℚ) (e f : I × I) : ℚ :=
  B⁻¹ e.2 f.1

private lemma det_updates {I D : Type*} [Fintype I] [Fintype D] [DecidableEq I]
    [DecidableEq D] (B : Matrix I I ℚ) (hB : B.det ≠ 0)
    (e : D → I × I) (a : D → ℚ) :
    (B + ∑ k, edge (e k) (a k)).det =
      B.det * ((1 : Matrix D D ℚ) + Matrix.of (fun i j => a j * inner B (e i) (e j))).det := by
  classical
  let X : Matrix I D ℚ := fun i k => if i = (e k).1 then a k else 0
  let Y : Matrix D I ℚ := fun k j => if j = (e k).2 then 1 else 0
  have hXY : X * Y = ∑ k, edge (e k) (a k) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.sum_apply, edge, Matrix.single_apply, X, Y]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hi : i = (e k).1 <;> by_cases hj : j = (e k).2 <;>
      simp [hi, hj, eq_comm]
  have hYX : Y * (B⁻¹ * X) = Matrix.of (fun i j => a j * inner B (e i) (e j)) := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Y, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', mem_univ, if_true]
    rw [Matrix.mul_apply]
    simp [X, inner, mul_ite, mul_comm]
  rw [← hXY, ← hYX, ← Matrix.det_one_add_mul_comm, ← Matrix.det_mul, Matrix.mul_add,
    Matrix.mul_one, ← Matrix.mul_assoc B (B⁻¹ * X) Y, ← Matrix.mul_assoc B B⁻¹ X, Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB),
    Matrix.one_mul]

private lemma edge_neg {I : Type*} [DecidableEq I] (e : I × I) (a : ℚ) :
    edge e (-a) = -edge e a := by
  ext i j
  by_cases hi : e.1 = i ∧ e.2 = j <;> simp [edge, Matrix.single_apply, hi]


-- The restricted columns of B give a full-rank right factor annihilated by the inverse block.
private lemma inverse_restriction {I J K : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [Fintype K] [DecidableEq K] (B : Matrix I I ℚ) (hB : B.det ≠ 0)
    (T C : Finset I) (r : J → I) (s : K → I)
    (hr : ∀ j, r j ∉ C) (hs : ∀ k, s k ∈ T)
    (hz : ∀ i j, i ∉ T → j ∈ C → B i j = 0) :
    Separates (B⁻¹.submatrix r s) (T.card - C.card) := by
  classical
  let D : Matrix T C ℚ := B.submatrix Subtype.val Subtype.val
  let E : Matrix J T ℚ := B⁻¹.submatrix r Subtype.val
  let G : Matrix C T ℚ := B⁻¹.submatrix Subtype.val Subtype.val
  have hrestrict (i j : I) (hj : j ∈ C) :
      (∑ k : T, B⁻¹ i k * B k j) = (1 : Matrix I I ℚ) i j := by
    rw [← Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB), Matrix.mul_apply]
    rw [← Finset.sum_subset (Finset.subset_univ T)
      (fun k _ hk => show B⁻¹ i k * B k j = 0 by rw [hz k j hk hj, mul_zero])]
    exact Finset.sum_attach T (fun k => B⁻¹ i k * B k j)
  have hG : G * D = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    change (∑ k : T, B⁻¹ i k * B k j) = (1 : Matrix C C ℚ) i j
    rw [hrestrict _ _ j.property]
    by_cases hij : i = j
    · subst j
      simp
    · have hn : (i : I) ≠ (j : I) := fun h => hij (Subtype.ext h)
      rw [Matrix.one_apply_ne hn, Matrix.one_apply_ne hij]
  have hE : E * D = 0 := by
    ext i j
    rw [Matrix.mul_apply]
    change (∑ k : T, B⁻¹ (r i) k * B k j) = 0
    have hn : r i ≠ (j : I) := fun h => hr i (h.symm ▸ j.property)
    rw [hrestrict _ _ j.property, Matrix.one_apply_ne hn]
  have hd : C.card ≤ D.rank := by
    simpa [hG] using Matrix.rank_mul_le_right G D
  have he := Matrix.rank_add_rank_le_card_of_mul_eq_zero hE
  simp only [Fintype.card_coe] at he
  have hc : (B⁻¹.submatrix r s).rank ≤ E.rank := by
    exact E.rank_submatrix_le id (fun k => ⟨s k, hs k⟩)
  exact separates_mono (separates_of_rank _) (by omega)

private lemma update_one {I : Type*} [Fintype I] [DecidableEq I]
    (B : Matrix I I ℚ) (hB : B.det ≠ 0) (e : I × I) (a : ℚ) :
    (B + edge e a).det = B.det * (1 + a * inner B e e) := by
  simpa [Matrix.det_fin_one, Matrix.add_apply] using
    det_updates B hB (fun _ : Fin 1 => e) (fun _ => a)

private lemma update_two {I : Type*} [Fintype I] [DecidableEq I]
    (B : Matrix I I ℚ) (hB : B.det ≠ 0) (e f : I × I) (a b : ℚ) :
    (B + edge e a + edge f b).det = B.det *
      ((1 + a * inner B e e) * (1 + b * inner B f f) -
        (b * inner B e f) * (a * inner B f e)) := by
  simpa [Fin.sum_univ_two, Matrix.det_fin_two, Matrix.add_apply, Matrix.one_apply, add_assoc,
    Matrix.cons_val_zero, Matrix.cons_val_one] using
    det_updates B hB ![e,f] ![a,b]

private lemma update_three {I : Type*} [Fintype I] [DecidableEq I]
    (B : Matrix I I ℚ) (hB : B.det ≠ 0) (e f h : I × I) (a b c : ℚ) :
    (B + edge e a + edge f b + edge h c).det = B.det * (
      (1 + a * inner B e e) *
        ((1 + b * inner B f f) * (1 + c * inner B h h) -
          (c * inner B f h) * (b * inner B h f)) -
      (b * inner B e f) *
        ((a * inner B f e) * (1 + c * inner B h h) -
          (c * inner B f h) * (a * inner B h e)) +
      (c * inner B e h) *
        ((a * inner B f e) * (b * inner B h f) -
          (1 + b * inner B f f) * (a * inner B h e))) := by
  have hs : B + (∑ k : Fin 3, edge (![e,f,h] k) (![a,b,c] k)) =
      B + edge e a + edge f b + edge h c := by simp [Fin.sum_univ_three, add_assoc]
  rw [← hs, det_updates B hB, Matrix.det_fin_three]
  norm_num [Matrix.add_apply, Matrix.one_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two]
  ring <;> simp


-- A single pivot leaves only the two mixed terms once the single-edge determinants vanish.
private lemma one_pivot {I : Type*} [Fintype I] [DecidableEq I]
    (A B : Matrix I I ℚ) (z : I × I) (hBA : B + edge z (-1) = A)
    (hB : B.det ≠ 0) (hA : A.det = 0)
    (p q : I × I) (c d : ℚ) (hp : (A + edge p c).det = 0) (hq : (A + edge q d).det = 0) :
    (A + edge p c + edge q d).det = -(B.det * c * d) *
      (inner B z p * inner B q z * inner B p q +
        inner B z q * inner B p z * inner B q p) := by
  have hz := update_one B hB z (-1)
  rw [hBA, hA] at hz
  have hzz : inner B z z = 1 := by
    have hz' := (mul_eq_zero.mp hz.symm).resolve_left hB
    linear_combination -hz'
  have hz' : 1 + (-1) * inner B z z = 0 := by rw [hzz]; norm_num
  have aux (e : I × I) (a : ℚ) (he : (A + edge e a).det = 0) :
      a * inner B z e * inner B e z = 0 := by
    have hx := update_two B hB z e (-1) a
    rw [hBA, he, hz'] at hx
    have hx' := (mul_eq_zero.mp hx.symm).resolve_left hB
    linear_combination hx'
  have hpp := aux p c hp
  have hqq := aux q d hq
  rw [← hBA, update_three B hB, hz']
  linear_combination
    B.det * (1 + d * inner B q q) * hpp + B.det * (1 + c * inner B p p) * hqq

private lemma inner_transpose_factor {I J : Type*} {A : Matrix I J ℚ} {k : ℕ}
    (h : Separates A k) : Separates Aᵀ k := by
  obtain ⟨f, g, h⟩ := h
  exact ⟨g, f, by intro j i; simpa only [Matrix.transpose_apply, mul_comm] using h i j⟩

private lemma one_pivot_cut {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (A : Matrix I I ℚ) (T L R : Finset I)
    (P Q : J → I × I) (c d : J → ℚ) (z : I × I)
    (hB : (A + edge z 1).det ≠ 0) (hA : A.det = 0)
    (hP : ∀ i, (A + edge (P i) (c i)).det = 0)
    (hQ : ∀ i, (A + edge (Q i) (d i)).det = 0)
    (ht : L.card ≤ T.card) (hb : R.card ≤ (Finset.univ \ T).card)
    (hPR : ∀ i, (P i).2 ∉ R) (hQL : ∀ i, (Q i).2 ∉ L)
    (hPT : ∀ i, (P i).1 ∈ T) (hQT : ∀ i, (Q i).1 ∉ T)
    (hAL : ∀ i j, i ∉ T → j ∈ L → A i j = 0)
    (hAR : ∀ i j, i ∈ T → j ∈ R → A i j = 0) :
    Separates (Matrix.of fun i j => (A + edge (P i) (c i) + edge (Q j) (d j)).det)
      (Fintype.card I - L.card - R.card + 1) := by
  classical
  let B := A + edge z 1
  let D : Finset I := Finset.univ \ T
  let L' := if z.1 ∈ T then L else L.erase z.2
  let R' := if z.1 ∈ T then R.erase z.2 else R
  have hs : B + edge z (-1) = A := by
    change A + edge z 1 + edge z (-(1 : ℚ)) = A
    rw [edge_neg, add_neg_cancel_right]
  have hL' : L' ⊆ L := by
    dsimp [L']
    split
    · exact Subset.rfl
    · exact Finset.erase_subset _ _
  have hR' : R' ⊆ R := by
    dsimp [R']
    split
    · exact Finset.erase_subset _ _
    · exact Subset.rfl
  have hcards : L.card + R.card ≤ L'.card + R'.card + 1 := by
    dsimp [L', R']
    split_ifs
    · have hh := Finset.card_erase_add_one (s := R) (a := z.2)
      by_cases h : z.2 ∈ R
      · have := hh h
        omega
      · rw [Finset.erase_eq_of_notMem h]
        omega
    · have hh := Finset.card_erase_add_one (s := L) (a := z.2)
      by_cases h : z.2 ∈ L
      · have := hh h
        omega
      · rw [Finset.erase_eq_of_notMem h]
        omega
  have hzL : ∀ i j, i ∉ T → j ∈ L' → B i j = 0 := by
    intro i j hi hj
    have hn : ¬ (z.1 = i ∧ z.2 = j) := by
      rintro ⟨rfl, rfl⟩
      simpa [L', hi] using hj
    simp [B, edge, Matrix.single_apply, hn, hAL i j hi (hL' hj)]
  have hzR : ∀ i j, i ∉ D → j ∈ R' → B i j = 0 := by
    intro i j hi hj
    have hiT : i ∈ T := by simpa [D] using hi
    have hn : ¬ (z.1 = i ∧ z.2 = j) := by
      rintro ⟨rfl, rfl⟩
      simpa [R', hiT] using hj
    simp [B, edge, Matrix.single_apply, hn, hAR i j hiT (hR' hj)]
  have a := inverse_restriction B hB D R' (fun i : J => (P i).2) (fun j : J => (Q j).1)
    (fun i hi => hPR i (hR' hi)) (fun j => by simp [D, hQT j]) hzR
  have b := inner_transpose_factor (inverse_restriction B hB T L'
    (fun j : J => (Q j).2) (fun i : J => (P i).1)
    (fun j hj => hQL j (hL' hj)) hPT hzL)
  let C₁ : Matrix J J ℚ := fun i j =>
    (-(B.det * c i) * inner B z (P i)) * inner B (P i) (Q j) * (d j * inner B (Q j) z)
  let C₂ : Matrix J J ℚ := fun i j =>
    (-(B.det * c i) * inner B (P i) z) * inner B (Q j) (P i) * (d j * inner B z (Q j))
  have a' : Separates C₁ (D.card - R'.card) := separates_mul_row_col a
    (fun i => -(B.det * c i) * inner B z (P i)) (fun j => d j * inner B (Q j) z)
  have b' : Separates C₂ (T.card - L'.card) := separates_mul_row_col b
    (fun i => -(B.det * c i) * inner B (P i) z) (fun j => d j * inner B z (Q j))
  have heq : (Matrix.of fun i j => (A + edge (P i) (c i) + edge (Q j) (d j)).det) =
      C₁ + C₂ := by
    ext i j
    rw [Matrix.of_apply, one_pivot A B z hs hB hA _ _ _ _ (hP i) (hQ j), Matrix.add_apply]
    dsimp only [C₁, C₂]
    ring
  rw [heq]
  have hl := Finset.card_le_card hL'
  have hr := Finset.card_le_card hR'
  have hsum : T.card + D.card = Fintype.card I := by
    simp [D, Finset.card_sdiff, Finset.subset_univ, Nat.add_sub_of_le
      (show T.card ≤ Fintype.card I from Finset.card_le_univ T)]
  exact separates_mono (separates_add a' b') (by change R.card ≤ D.card at hb; omega)


private lemma det_corner (M : Matrix (Fin 4) (Fin 4) ℚ)
    (h00 : M 0 0 = 0) (h01 : M 0 1 = 0) (h10 : M 1 0 = 0) (h11 : M 1 1 = 0) :
    M.det = (M 0 2 * M 1 3 - M 0 3 * M 1 2) * (M 2 0 * M 3 1 - M 2 1 * M 3 0) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [h00, h01, mul_zero, zero_mul, zero_add, Matrix.det_fin_three, Matrix.submatrix_apply]
  change (-1 : ℚ)^2 * M 0 2 *
    (M 1 0 * M 2 1 * M 3 3 - M 1 0 * M 2 3 * M 3 1 -
      M 1 1 * M 2 0 * M 3 3 + M 1 1 * M 2 3 * M 3 0 +
      M 1 3 * M 2 0 * M 3 1 - M 1 3 * M 2 1 * M 3 0) +
    (-1 : ℚ)^3 * M 0 3 *
    (M 1 0 * M 2 1 * M 3 2 - M 1 0 * M 2 2 * M 3 1 -
      M 1 1 * M 2 0 * M 3 2 + M 1 1 * M 2 2 * M 3 0 +
      M 1 2 * M 2 0 * M 3 1 - M 1 2 * M 2 1 * M 3 0) = _
  rw [h10, h11]
  ring

private lemma two_pivot_diag {I : Type*} [Fintype I] [DecidableEq I]
    (B : Matrix I I ℚ) (hB : B.det ≠ 0) (e : I × I) (a : ℚ)
    (hz : (B + edge e (-a)).det = 0) :
    1 + (-a) * inner B e e = 0 := by
  have h := update_one B hB e (-a)
  rw [hz] at h
  exact (mul_eq_zero.mp h.symm).resolve_left hB

private lemma two_pivot_cross {I : Type*} [Fintype I] [DecidableEq I]
    (A B : Matrix I I ℚ) (hB : B.det ≠ 0) (r s : I × I) (a b : ℚ)
    (hBA : B + edge r (-a) + edge s (-b) = A) (hA : A.det = 0)
    (hz : ∀ e, (A + edge e 1).det = 0)
    (hr : 1 + (-a) * inner B r r = 0) (hs : 1 + (-b) * inner B s s = 0) :
    inner B r s = 0 := by
  have hp := update_two B hB r s (-a) (-b)
  rw [hBA, hA, hr, hs] at hp
  have hp' := (mul_eq_zero.mp hp.symm).resolve_left hB
  let x : I × I := (s.1, r.2)
  have hk := update_three B hB r s x (-a) (-b) 1
  rw [hBA, hz, hr, hs] at hk
  have hk' := (mul_eq_zero.mp hk.symm).resolve_left hB
  have he1 : inner B r x = inner B r s := rfl
  have he2 : inner B s x = inner B s s := rfl
  have he3 : inner B x r = inner B r r := rfl
  have he4 : inner B x s = inner B r s := rfl
  have he5 : inner B x x = inner B r s := rfl
  have hr' : (-a) * inner B r r = -1 := by linear_combination hr
  rw [he1, he2, he3, he4, he5, hr'] at hk'
  linear_combination hk' - hp' + inner B r s * hs

private lemma update_four {I : Type*} [Fintype I] [DecidableEq I]
    (B : Matrix I I ℚ) (hB : B.det ≠ 0) (r s p q : I × I) (a b c d : ℚ)
    (hr : 1 + (-a) * inner B r r = 0) (hs : 1 + (-b) * inner B s s = 0)
    (hrs : inner B r s = 0) (hsr : inner B s r = 0) :
    (B + edge r (-a) + edge s (-b) + edge p c + edge q d).det =
      B.det * a * b * c * d *
        (inner B r p * inner B s q - inner B r q * inner B s p) *
        (inner B p r * inner B q s - inner B p s * inner B q r) := by
  let e : Fin 4 → I × I := ![r,s,p,q]
  let u : Fin 4 → ℚ := ![-a,-b,c,d]
  let M : Matrix (Fin 4) (Fin 4) ℚ := 1 + Matrix.of (fun i j => u j * inner B (e i) (e j))
  have heq : B + (∑ k, edge (e k) (u k)) =
      B + edge r (-a) + edge s (-b) + edge p c + edge q d := by
    simp [Fin.sum_univ_four, e, u, add_assoc]
  rw [← heq, det_updates B hB]
  change B.det * M.det = _
  have hm00 : M 0 0 = 0 := by simpa [M, Matrix.add_apply, e, u] using hr
  have hm11 : M 1 1 = 0 := by simpa [M, Matrix.add_apply, e, u] using hs
  have hm01 : M 0 1 = 0 := by norm_num [M, Matrix.add_apply, Matrix.one_apply, e, u, hrs]
  have hm10 : M 1 0 = 0 := by norm_num [M, Matrix.add_apply, Matrix.one_apply, e, u, hsr]
  rw [det_corner M hm00 hm01 hm10 hm11]
  norm_num [M, Matrix.add_apply, Matrix.one_apply, e, u]
  ring

-- With no single pivot, the two complementary minors give four products of separated factors.
private lemma two_pivot_bound {I J : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℚ) (P Q : J → I × I) (c d : J → ℚ)
    (hA : A.det = 0)
    (hP : ∀ i, (A + edge (P i) (c i)).det = 0)
    (hQ : ∀ i, (A + edge (Q i) (d i)).det = 0)
    (hz : ∀ e, (A + edge e 1).det = 0) :
    Separates (Matrix.of fun i j => (A + edge (P i) (c i) + edge (Q j) (d j)).det) 4 := by
  classical
  by_cases he : ∃ i j, (A + edge (P i) (c i) + edge (Q j) (d j)).det ≠ 0
  · obtain ⟨i₀, j₀, hb⟩ := he
    let r := P i₀
    let s := Q j₀
    let a := c i₀
    let b := d j₀
    let B := A + edge r a + edge s b
    have hrA : B + edge r (-a) = A + edge s b := by
      dsimp [B]
      rw [edge_neg]
      abel
    have hsA : B + edge s (-b) = A + edge r a := by
      dsimp [B]
      rw [edge_neg, add_neg_cancel_right]
    have hBA : B + edge r (-a) + edge s (-b) = A := by
      rw [hrA, edge_neg, add_neg_cancel_right]
    have hBA' : B + edge s (-b) + edge r (-a) = A := by
      rw [hsA, edge_neg, add_neg_cancel_right]
    have hr := two_pivot_diag B hb r a (hrA.symm ▸ hQ j₀)
    have hs := two_pivot_diag B hb s b (hsA.symm ▸ hP i₀)
    have hrs := two_pivot_cross A B hb r s a b hBA hA hz hr hs
    have hsr := two_pivot_cross A B hb s r b a hBA' hA hz hs hr
    refine ⟨fun i k => (B.det * a * b * c i) *
      ![inner B r (P i) * inner B (P i) r,
        -(inner B r (P i) * inner B (P i) s),
        -(inner B s (P i) * inner B (P i) r),
        inner B s (P i) * inner B (P i) s] k,
      fun j k => d j *
      ![inner B s (Q j) * inner B (Q j) s,
        inner B s (Q j) * inner B (Q j) r,
        inner B r (Q j) * inner B (Q j) s,
        inner B r (Q j) * inner B (Q j) r] k, ?_⟩
    intro i j
    simp only [Matrix.of_apply]
    rw [← hBA, update_four B hb _ _ _ _ _ _ _ _ hr hs hrs hsr, Fin.sum_univ_four]
    simp
    ring
  · refine ⟨fun _ _ => 0, fun _ _ => 0, ?_⟩
    intro i j
    have he' : (A + edge (P i) (c i) + edge (Q j) (d j)).det = 0 :=
      not_not.mp (fun h => he ⟨i,j,h⟩)
    simp [he']


private lemma cut_bound {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (A : Matrix I I ℚ) (T L R : Finset I)
    (P Q : J → I × I) (c d : J → ℚ)
    (hA : A.det = 0)
    (hP : ∀ i, (A + edge (P i) (c i)).det = 0)
    (hQ : ∀ i, (A + edge (Q i) (d i)).det = 0)
    (ht : L.card ≤ T.card) (hb : R.card ≤ (Finset.univ \ T).card)
    (hPR : ∀ i, (P i).2 ∉ R) (hQL : ∀ i, (Q i).2 ∉ L)
    (hPT : ∀ i, (P i).1 ∈ T) (hQT : ∀ i, (Q i).1 ∉ T)
    (hAL : ∀ i j, i ∉ T → j ∈ L → A i j = 0)
    (hAR : ∀ i j, i ∈ T → j ∈ R → A i j = 0) :
    Separates (Matrix.of fun i j => (A + edge (P i) (c i) + edge (Q j) (d j)).det)
      (max 4 (Fintype.card I - L.card - R.card + 1)) := by
  classical
  by_cases he : ∃ e, (A + edge e 1).det ≠ 0
  · obtain ⟨z, hz⟩ := he
    exact separates_mono
      (one_pivot_cut A T L R P Q c d z hz hA hP hQ ht hb hPR hQL hPT hQT hAL hAR)
      (le_max_right _ _)
  · have hz (e : I × I) : (A + edge e 1).det = 0 := not_not.mp (fun h => he ⟨e,h⟩)
    exact separates_mono (two_pivot_bound A P Q c d hA hP hQ hz) (le_max_left _ _)


private lemma grouped_prod {α : Type*} {d : ℕ} (c : Fin d → α) (u : α → ℚ) :
    ((List.ofFn c : Multiset α).map u).prod = ∏ k, u (c k) := by
  change (List.map u (List.ofFn c)).prod = _
  rw [List.map_ofFn, List.prod_ofFn]
  rfl

-- The polynomial factors group by the multiset of selected coordinates.
private lemma root_matrix_bound {m b d : ℕ} {A : Matrix (Fin m) (Fin m) ℚ}
    (hs : Separates A b) (r : Fin d → ℚ) (hr : ∀ k, r k ≠ 0)
    (hdiag : ∀ i, A i i = 0)
    (hoff : ∀ i j, i ≠ j → ∃ k, A i j = r k) :
    m ≤ (b + d).choose d := by
  classical
  obtain ⟨f, g, hf⟩ := hs
  let α := Option (Fin b)
  let f' : Fin m → α → ℚ := fun i => Option.elim' 1 (f i)
  let g' : Fin m → α → ℚ := fun j => Option.elim' 1 (g j)
  let w : Fin d → α → ℚ := fun k => Option.elim' (-r k) (fun _ => 1)
  let tag : (Fin d → α) → Sym α d := fun c =>
    ⟨(List.ofFn c : Multiset α), by simp⟩
  let W : Sym α d → ℚ := fun s =>
    ∑ c ∈ Finset.univ.filter (fun c => tag c = s), ∏ k, w k (c k)
  let B : Matrix (Fin m) (Fin m) ℚ := fun i j => ∏ k, (A i j - r k)
  have hb : Separates B (Fintype.card (Sym α d)) := by
    refine separates_fintype
      (fun i s => W s * ((s : Multiset α).map (f' i)).prod)
      (fun j s => ((s : Multiset α).map (g' j)).prod) ?_
    intro i j
    have h1 (k : Fin d) : A i j - r k = ∑ a : α, w k a * (f' i a * g' j a) := by
      change _ = ∑ a : Option (Fin b), _
      rw [Fintype.sum_option, hf i j]
      simp [w, f', g', sub_eq_add_neg, add_comm]
    change (∏ k, (A i j - r k)) = _
    simp_rw [h1]
    rw [Fintype.prod_sum]
    calc
      _ = ∑ c : Fin d → α, (∏ k, w k (c k)) *
          (((tag c : Sym α d).toMultiset.map (f' i)).prod *
            ((tag c : Sym α d).toMultiset.map (g' j)).prod) := by
        apply Finset.sum_congr rfl
        intro c _
        dsimp only [tag, Sym.toMultiset]
        rw [grouped_prod, grouped_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      _ = ∑ s : Sym α d, ∑ c ∈ Finset.univ.filter (fun c => tag c = s),
          (∏ k, w k (c k)) *
            (((tag c : Sym α d).toMultiset.map (f' i)).prod *
              ((tag c : Sym α d).toMultiset.map (g' j)).prod) := by
        exact (Finset.sum_fiberwise Finset.univ tag _).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro s _
        simp only [W, mul_assoc, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro c hc
        rw [(Finset.mem_filter.mp hc).2]
  have hB : B = Matrix.diagonal (fun _ : Fin m => ∏ k, -r k) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [B, hdiag]
    · obtain ⟨k, hk⟩ := hoff i j hij
      rw [Matrix.diagonal_apply_ne _ hij]
      change (∏ k, (A i j - r k)) = 0
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by rw [hk, sub_self])
  have hD : (∏ k, -r k) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => neg_ne_zero.mpr (hr k)
  have hrank : B.rank = m := by
    apply (Matrix.rank_of_det_ne_zero (A := B) ?_).trans (Fintype.card_fin m)
    rw [hB, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ => hD
  have hc := separates_rank hb
  rw [hrank, Sym.card_sym_eq_choose] at hc
  simpa [α, Fintype.card_option, Nat.add_right_comm] using hc

private lemma neq_matrix_rank {m : ℕ} (hm : 2 ≤ m) {c : ℚ} (hc : c ≠ 0)
    (A : Matrix (Fin m) (Fin m) ℚ)
    (ha : ∀ i j, A i j = if i = j then 0 else c) : A.rank = m := by
  classical
  have hk : LinearMap.ker A.mulVecLin = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    let S : ℚ := ∑ j, x j
    have hs (i : Fin m) : x i = S := by
      have he : (A.mulVecLin x) i = c * (S - x i) := by
        rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
        simp_rw [ha, ite_mul, zero_mul]
        rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i)]
        simp only [if_pos, add_zero]
        have hn (j : Fin m) (hj : j ∈ Finset.univ.erase i) : i ≠ j :=
          Ne.symm (Finset.ne_of_mem_erase hj)
        have he : (∑ j ∈ Finset.univ.erase i, if i = j then 0 else c * x j) =
            ∑ j ∈ Finset.univ.erase i, c * x j :=
          Finset.sum_congr rfl (fun j hj => if_neg (hn j hj))
        rw [he, ← Finset.mul_sum]
        change _ = c * ((∑ j, x j) - x i)
        rw [← Finset.sum_erase_add Finset.univ x (Finset.mem_univ i), add_sub_cancel_right]
      rw [hx, Pi.zero_apply] at he
      exact (sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left hc)).symm
    have hS : S = (m : ℚ) * S := by
      change (∑ j, x j) = _
      simp [hs]
    have hn : (m : ℚ) ≠ 1 := by exact_mod_cast (show m ≠ 1 by omega)
    have hz : ((m : ℚ) - 1) * S = 0 := by linear_combination -hS
    have hz' := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hn)
    funext i
    rw [hs, hz', Pi.zero_apply]
  rw [Matrix.rank, LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp hk)]
  simp [Module.finrank_pi]

private lemma levels_bound {m b : ℕ} (hm : 2 ≤ m) (levels : Finset ℕ)
    (N : Fin m → Fin m → ℕ)
    (hs : Separates (Matrix.of fun i j => (N i j : ℚ)) b)
    (hdiag : ∀ i, N i i = 0) (hpos : ∀ i j, i ≠ j → 0 < N i j)
    (hoff : ∀ i j, i ≠ j → N i j ∈ levels) :
    m ≤ (b + levels.card).choose levels.card ∧ (levels.card = 1 → m ≤ b) := by
  classical
  let A : Matrix (Fin m) (Fin m) ℚ := Matrix.of fun i j => (N i j : ℚ)
  let e := levels.equivFin
  let r : Fin levels.card → ℚ := fun k =>
    if (e.symm k : ℕ) = 0 then 1 else (e.symm k : ℕ)
  refine ⟨root_matrix_bound (A := A) hs r ?_ ?_ ?_, ?_⟩
  · intro k
    dsimp [r]
    split
    · norm_num
    · exact_mod_cast (by assumption : (e.symm k : ℕ) ≠ 0)
  · intro i
    simp [A, hdiag]
  · intro i j hij
    refine ⟨e ⟨N i j, hoff i j hij⟩, ?_⟩
    simp [A, r, Nat.ne_of_gt (hpos i j hij)]
  · intro hd
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hd
    let i : Fin m := ⟨0, by omega⟩
    let j : Fin m := ⟨1, by omega⟩
    have hij : i ≠ j := fun h => by have := congrArg Fin.val h; contradiction
    have hz' (i j : Fin m) (hij : i ≠ j) : N i j = z := by
      simpa [hz] using hoff i j hij
    have hzp : z ≠ 0 := by rw [← hz' i j hij]; exact Nat.ne_of_gt (hpos i j hij)
    have hzc : (z : ℚ) ≠ 0 := by exact_mod_cast hzp
    have hAR := neq_matrix_rank hm hzc A (by
      intro a b
      by_cases hab : a = b
      · subst b
        simp [A, hdiag]
      · simp [A, hab, hz' a b hab])
    simpa only [hAR] using separates_rank (A := A) hs


private def indicator {I : Type*} [DecidableEq I] (W : Finset (I × I)) : Matrix I I ℚ :=
  fun i j => if (i,j) ∈ W then 1 else 0

private noncomputable def countOf {I : Type*} [Fintype I] [DecidableEq I]
    (W : Finset (I × I)) : ℕ :=
  (@Finset.filter (Equiv.Perm I) (fun π => ∀ i, (i, π i) ∈ W)
    (fun _ => Classical.propDecidable _) Finset.univ).card

private def wordOf {I J : Type*} [DecidableEq I]
    (F : Finset (I × I)) (P Q : J → I × I) (X Y : Finset J) : Finset (I × I) :=
  F ∪ (X.image P ∪ Y.image Q)

private lemma word_mono {I J : Type*} [DecidableEq I] (F : Finset (I × I))
    (P Q : J → I × I) {X X' Y Y' : Finset J} (hx : X ⊆ X') (hy : Y ⊆ Y') :
    wordOf F P Q X Y ⊆ wordOf F P Q X' Y' :=
  Finset.union_subset_union (fun _ h => h)
    (Finset.union_subset_union (Finset.image_mono P hx) (Finset.image_mono Q hy))

private lemma board_indicator {I : Type*} [DecidableEq I] {W H : Finset (I × I)}
    (h : W ⊆ H) : board H (fun e => if e ∈ W then 1 else 0) = indicator W := by
  ext i j
  by_cases hw : (i,j) ∈ W
  · simp [indicator, board, hw, h hw]
  · simp [indicator, board, hw]

private lemma count_perm {I : Type*} [Fintype I] [DecidableEq I]
    (W : Finset (I × I)) : (indicator W).permanent = (countOf W : ℚ) := by
  classical
  rw [perm_rows, countOf, Finset.card_eq_sum_ones]
  push_cast
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro π _
  by_cases h : ∀ i, (i, π i) ∈ W
  · simp [indicator, h]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [indicator, hi])]
    have hp : ¬∀ j, (j, π j) ∈ W := fun h' => hi (h' i)
    simp [hp]

private lemma det_count_zero {I : Type*} [Fintype I] [DecidableEq I]
    (M W : Finset (I × I)) (h : countOf W = 0) : (masked M (indicator W)).det = 0 := by
  classical
  rw [det_rows]
  apply Finset.sum_eq_zero
  intro π _
  have hp : ¬∀ i, (i, π i) ∈ W := by
    intro hπ
    have hpos : 0 < countOf W := by
      unfold countOf
      exact Finset.card_pos.mpr ⟨π,
        (@Finset.mem_filter (Equiv.Perm I) (fun p => ∀ i, (i, p i) ∈ W)
          (fun _ => Classical.propDecidable _) Finset.univ π).mpr ⟨Finset.mem_univ _, hπ⟩⟩
    exact (Nat.ne_of_gt hpos) h
  obtain ⟨i, hi⟩ := not_forall.mp hp
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [masked, indicator, hi]), mul_zero]

private lemma masked_add_edge {I : Type*} [DecidableEq I] (M W : Finset (I × I))
    (e : I × I) (h : e ∉ W) :
    masked M (indicator (W ∪ {e})) =
      masked M (indicator W) + edge e (if e ∈ M then -1 else 1) := by
  ext i j
  by_cases h' : e = (i,j)
  · subst e
    by_cases hm : (i,j) ∈ M <;> simp [masked, indicator, edge, h, hm, Matrix.add_apply]
  · have hn : ¬(e.1 = i ∧ e.2 = j) := fun hn => h' (Prod.ext hn.1 hn.2)
    have he : (i,j) ≠ e := Ne.symm h'
    simp [masked, indicator, edge, Matrix.add_apply, Matrix.single_apply, hn, he]

private lemma masked_cross_bound {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (M F : Finset (I × I)) (T L R : Finset I)
    (P Q : J → I × I)
    (hF : countOf F = 0)
    (hP : ∀ i, countOf (F ∪ {P i}) = 0)
    (hQ : ∀ i, countOf (F ∪ {Q i}) = 0)
    (hFP : ∀ i, P i ∉ F) (hFQ : ∀ j, Q j ∉ F)
    (ht : L.card ≤ T.card) (hb : R.card ≤ (Finset.univ \ T).card)
    (hPR : ∀ i, (P i).2 ∉ R) (hQL : ∀ i, (Q i).2 ∉ L)
    (hPT : ∀ i, (P i).1 ∈ T) (hQT : ∀ i, (Q i).1 ∉ T)
    (hAL : ∀ i j, i ∉ T → j ∈ L → (i,j) ∉ F)
    (hAR : ∀ i j, i ∈ T → j ∈ R → (i,j) ∉ F) :
    Separates (Matrix.of fun i j => (masked M (indicator (wordOf F P Q {i} {j}))).det)
      (max 4 (Fintype.card I - L.card - R.card + 1)) := by
  classical
  let A := masked M (indicator F)
  let c : J → ℚ := fun i => if P i ∈ M then -1 else 1
  let d : J → ℚ := fun j => if Q j ∈ M then -1 else 1
  have he (i j : J) : P i ≠ Q j := by
    intro h
    exact hQT j ((congrArg Prod.fst h) ▸ hPT i)
  have hAP (i : J) : masked M (indicator (F ∪ {P i})) = A + edge (P i) (c i) :=
    masked_add_edge M F (P i) (hFP i)
  have hAQ (j : J) : masked M (indicator (F ∪ {Q j})) = A + edge (Q j) (d j) :=
    masked_add_edge M F (Q j) (hFQ j)
  have hW (i j : J) : masked M (indicator (wordOf F P Q {i} {j})) =
      A + edge (P i) (c i) + edge (Q j) (d j) := by
    have h : Q j ∉ F ∪ {P i} := by simp [hFQ j, Ne.symm (he i j)]
    rw [show wordOf F P Q {i} {j} = (F ∪ {P i}) ∪ {Q j} by simp [wordOf, union_assoc],
      masked_add_edge M _ _ h, hAP]
  have hh := cut_bound A T L R P Q c d (det_count_zero M F hF)
    (fun i => by rw [← hAP]; exact det_count_zero M _ (hP i))
    (fun j => by rw [← hAQ]; exact det_count_zero M _ (hQ j))
    ht hb hPR hQL hPT hQT
    (fun i j hi hj => by simp [A, masked, indicator, hAL i j hi hj])
    (fun i j hi hj => by simp [A, masked, indicator, hAR i j hi hj])
  have hmat : (Matrix.of fun i j => (masked M (indicator (wordOf F P Q {i} {j}))).det) =
      Matrix.of (fun i j => (A + edge (P i) (c i) + edge (Q j) (d j)).det) := by
    ext i j
    simp only [Matrix.of_apply, hW]
  rwa [hmat]

private lemma matching_bound (n g m : ℕ) (H : Finset (Fin n × Fin n))
    (mask : Fin (4^g) → Finset (Fin n × Fin n)) (neg : Fin (4^g) → Bool)
    (hexp : ∀ w, (2 : ℚ)^g * (board H w).permanent =
      ∑ a, (boolSign (neg a) : ℚ) * (masked (mask a) (board H w)).det)
    (rows left right S : Finset (Fin n)) (F : Finset (Fin n × Fin n))
    (P Q : Fin m → Fin n × Fin n) (levels : Finset ℕ)
    (hS : S = Finset.univ \ (left ∪ right))
    (hm : 2 ≤ m) (hd : Disjoint left right) (hleft : left.card ≤ rows.card)
    (hwidth : rows.card - left.card ≤ S.card)
    (hF : F ⊆ rows.product (left ∪ S) ∪ (Finset.univ \ rows).product (right ∪ S))
    (hP : ∀ i, P i ∈ rows.product (left ∪ S))
    (hQ : ∀ i, Q i ∈ (Finset.univ \ rows).product (right ∪ S))
    (hD : Disjoint F (Finset.univ.image P ∪ Finset.univ.image Q))
    (hH : wordOf F P Q Finset.univ Finset.univ ⊆ H)
    (hrel : ∀ X Y, 0 < countOf (wordOf F P Q X Y) ↔ ∃ i ∈ X, ∃ j ∈ Y, i ≠ j)
    (hlevels : ∀ i j, i ≠ j → countOf (wordOf F P Q {i} {j}) ∈ levels) :
    m ≤ (4^g * max 4 (S.card+1) + levels.card).choose levels.card ∧
      (levels.card = 1 → m ≤ 4^g * max 4 (S.card+1)) := by
  classical
  have hNoF : countOf F = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro h
    simpa using (hrel ∅ ∅).mp (by simpa [wordOf] using h)
  have hNoP (i : Fin m) : countOf (F ∪ {P i}) = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro h
    simpa using (hrel {i} ∅).mp (by simpa [wordOf] using h)
  have hNoQ (i : Fin m) : countOf (F ∪ {Q i}) = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro h
    simpa using (hrel ∅ {i}).mp (by simpa [wordOf] using h)
  have hFP (i : Fin m) : P i ∉ F := fun hi =>
    (Finset.disjoint_left.mp hD) hi
      (mem_union_left _ (mem_image_of_mem P (mem_univ i)))
  have hFQ (j : Fin m) : Q j ∉ F := fun hj =>
    (Finset.disjoint_left.mp hD) hj
      (mem_union_right _ (mem_image_of_mem Q (mem_univ j)))
  have hScol (j : Fin n) (hj : j ∈ S) : j ∉ left ∪ right := (mem_sdiff.mp (hS ▸ hj)).2
  have hLC (j : Fin n) (hj : j ∈ left ∪ S) : j ∉ right := by
    intro hr
    rcases mem_union.mp hj with hl | hs
    · exact (Finset.disjoint_left.mp hd) hl hr
    · exact hScol j hs (mem_union_right _ hr)
  have hRC (j : Fin n) (hj : j ∈ right ∪ S) : j ∉ left := by
    intro hl
    rcases mem_union.mp hj with hr | hs
    · exact (Finset.disjoint_left.mp hd) hl hr
    · exact hScol j hs (mem_union_left _ hl)
  have hAL (i j : Fin n) (hi : i ∉ rows) (hj : j ∈ left) : (i,j) ∉ F := by
    intro hh
    rcases mem_union.mp (hF hh) with ha | ha
    · exact hi (mem_product.mp ha).1
    · exact hRC j (mem_product.mp ha).2 hj
  have hAR (i j : Fin n) (hi : i ∈ rows) (hj : j ∈ right) : (i,j) ∉ F := by
    intro hh
    rcases mem_union.mp (hF hh) with ha | ha
    · exact hLC j (mem_product.mp ha).2 hj
    · exact (mem_sdiff.mp (mem_product.mp ha).1).2 hi
  have hLR : S.card + (left.card + right.card) = n := by
    rw [hS, ← card_union_of_disjoint hd, card_sdiff_add_card_eq_card (subset_univ _),
      card_univ, Fintype.card_fin]
  have hright : right.card ≤ (Finset.univ \ rows).card := by
    have hr := card_sdiff_add_card_eq_card (subset_univ rows)
    rw [card_univ, Fintype.card_fin] at hr
    omega
  have hcard : Fintype.card (Fin n) - left.card - right.card + 1 = S.card+1 := by
    rw [Fintype.card_fin]
    omega
  let D : Fin (4^g) → Matrix (Fin m) (Fin m) ℚ := fun a =>
    (boolSign (neg a) : ℚ) • Matrix.of (fun i j =>
      (masked (mask a) (indicator (wordOf F P Q {i} {j}))).det)
  have hDsep (a : Fin (4^g)) : Separates (D a) (max 4 (S.card+1)) := by
    have hs := masked_cross_bound (mask a) F rows left right P Q
      hNoF hNoP hNoQ hFP hFQ hleft hright
      (fun i => hLC _ (mem_product.mp (hP i)).2)
      (fun i => hRC _ (mem_product.mp (hQ i)).2)
      (fun i => (mem_product.mp (hP i)).1)
      (fun i => (mem_sdiff.mp (mem_product.mp (hQ i)).1).2) hAL hAR
    rw [hcard] at hs
    exact separates_scale hs _
  let N : Fin m → Fin m → ℕ := fun i j => countOf (wordOf F P Q {i} {j})
  have hmat : (Matrix.of fun i j => (N i j : ℚ)) = ((2 : ℚ)^g)⁻¹ • ∑ a, D a := by
    ext i j
    let W := wordOf F P Q {i} {j}
    have hWH : W ⊆ H := (word_mono F P Q (subset_univ _) (subset_univ _)).trans hH
    have hx := hexp (fun e => if e ∈ W then 1 else 0)
    rw [board_indicator hWH, count_perm] at hx
    change (countOf W : ℚ) = _
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, D, Matrix.of_apply]
    change (countOf W : ℚ) = ((2 : ℚ)^g)⁻¹ * ∑ a,
      (boolSign (neg a) : ℚ) * (masked (mask a) (indicator W)).det
    rw [← hx, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (by norm_num)), one_mul]
  have hNsep : Separates (Matrix.of fun i j => (N i j : ℚ)) (4^g * max 4 (S.card+1)) := by
    rw [hmat]
    simpa only [Fintype.card_fin] using separates_scale (separates_sum hDsep) (((2 : ℚ)^g)⁻¹)
  have hdiag (i : Fin m) : N i i = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro h
    simpa using (hrel {i} {i}).mp h
  have hoff (i j : Fin m) (hij : i ≠ j) : 0 < N i j :=
    (hrel {i} {j}).mpr ⟨i, mem_singleton_self _, j, mem_singleton_self _, hij⟩
  exact levels_bound hm levels N hNsep hdiag hoff hlevels


private lemma fin_decider (k : ℕ) :
    (fun a b : Fin k => Classical.propDecidable (a = b)) = instDecidableEqFin k :=
  Subsingleton.elim _ _

private lemma prod_decider (k : ℕ) :
    (fun a b : Fin k × Fin k => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq (Fin k × Fin k)) :=
  Subsingleton.elim _ _

private lemma ite_decider {α : Type*} {p : Prop} [d : Decidable p] (a b : α) :
    @ite α p d a b = @ite α p (Classical.propDecidable p) a b := by
  rw [Subsingleton.elim d (Classical.propDecidable p)]


private lemma boolSign_rat (q : Bool) :
    (boolSign q : ℚ) = if q then -1 else 1 := by
  cases q <;> norm_num [boolSign]

end PEqualNP.Outside.L_pcx_737

theorem PEqualNP.Outside.L_pcx_737 : (
letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
∀ (n g : ℕ) (H C₀ : Finset (Fin n × Fin n)) (flip : Bool)
  (U V : Fin g → Finset (Fin n × Fin n)),
  let I := Fin n
  let E := I × I
  let phase := fun (M : Finset E) (π : Equiv.Perm I) =>
    ∏ i, if (i,π i) ∈ M then (-1 : ℤ) else 1
  let mat : (E → ℚ) → Matrix I I ℚ := fun w i j => if (i,j) ∈ H then w (i,j) else 0
  let signed : Finset E → (E → ℚ) → Matrix I I ℚ := fun M w i j =>
    if (i,j) ∈ M then -(mat w i j) else mat w i j
  (∀ π : Equiv.Perm I, (∀ i, (i,π i) ∈ H) →
    (Equiv.Perm.sign π : ℤ) = (if flip then -1 else 1) * phase C₀ π *
      ∏ a, if phase (U a) π = -1 ∧ phase (V a) π = -1 then -1 else 1) →
  (∃ (mask : Fin (4^g) → Finset E) (minus : Fin (4^g) → Bool), ∀ w,
    (2 : ℚ)^g * (mat w).permanent =
      ∑ a, (if minus a then (-1 : ℚ) else 1) * (signed (mask a) w).det) ∧
  ∀ (m : ℕ) (rows left right : Finset I) (F : Finset E)
    (P Q : Fin m → E) (levels : Finset ℕ),
    let S := Finset.univ \ (left ∪ right)
    let L := rows.product (left ∪ S)
    let R := (Finset.univ \ rows).product (right ∪ S)
    let word := fun (X Y : Finset (Fin m)) => F ∪ (X.image P ∪ Y.image Q)
    let count := fun (W : Finset E) =>
      (Finset.univ.filter (fun π : Equiv.Perm I => ∀ i, (i,π i) ∈ W)).card
    let b := 4^g * max 4 (S.card+1)
    2 ≤ m → Disjoint left right → left.card ≤ rows.card →
    rows.card - left.card ≤ S.card → F ⊆ L ∪ R →
    (∀ i, P i ∈ L) → (∀ i, Q i ∈ R) →
    Disjoint F (Finset.univ.image P ∪ Finset.univ.image Q) →
    word Finset.univ Finset.univ ⊆ H →
    (∀ X Y, 0 < count (word X Y) ↔ ∃ i ∈ X, ∃ j ∈ Y, i ≠ j) →
    (∀ i j, i ≠ j → count (word {i} {j}) ∈ levels) →
    m ≤ (b+levels.card).choose levels.card ∧ (levels.card = 1 → m ≤ b)
) := by
  classical
  dsimp only
  intro n g H C₀ flip U V h
  have hc (π : Equiv.Perm (Fin n)) (hp : ∀ i, (i, π i) ∈ H) :
      (Equiv.Perm.sign π : ℤ) = PEqualNP.Outside.L_pcx_737.boolSign flip *
        PEqualNP.Outside.L_pcx_737.phaseInt C₀ π *
        ∏ a, if PEqualNP.Outside.L_pcx_737.phaseInt (U a) π = -1 ∧
          PEqualNP.Outside.L_pcx_737.phaseInt (V a) π = -1 then -1 else 1 := by
    have hh := h π hp
    rw [PEqualNP.Outside.L_pcx_737.fin_decider n] at hh
    simpa only [PEqualNP.Outside.L_pcx_737.boolSign, PEqualNP.Outside.L_pcx_737.phaseInt,
      PEqualNP.Outside.L_pcx_737.ite_decider] using hh
  obtain ⟨mask, neg, he⟩ := PEqualNP.Outside.L_pcx_737.expansion n g H C₀ flip U V hc
  constructor
  · refine ⟨mask, neg, fun w => ?_⟩
    rw [PEqualNP.Outside.L_pcx_737.fin_decider n]
    let A : Matrix (Fin n) (Fin n) ℚ := fun i j =>
      @ite ℚ ((i,j) ∈ H) (Classical.propDecidable _) (w (i,j)) 0
    let D (M : Finset (Fin n × Fin n)) : Matrix (Fin n) (Fin n) ℚ := fun i j =>
      @ite ℚ ((i,j) ∈ M) (Classical.propDecidable _) (-A i j) (A i j)
    have hb : PEqualNP.Outside.L_pcx_737.board H w = A := by
      apply Matrix.ext
      intro i j
      simpa only [PEqualNP.Outside.L_pcx_737.board, A] using
        (@PEqualNP.Outside.L_pcx_737.ite_decider ℚ ((i,j) ∈ H) _ (w (i,j)) 0)
    have hd (M : Finset (Fin n × Fin n)) : PEqualNP.Outside.L_pcx_737.masked M
        (PEqualNP.Outside.L_pcx_737.board H w) = D M := by
      rw [hb]
      apply Matrix.ext
      intro i j
      simpa only [PEqualNP.Outside.L_pcx_737.masked, D] using
        (@PEqualNP.Outside.L_pcx_737.ite_decider ℚ ((i,j) ∈ M) _ (-A i j) (A i j))
    change (2 : ℚ)^g * A.permanent =
      ∑ a, (@ite ℚ (neg a = true) (Classical.propDecidable _) (-1) 1) * (D (mask a)).det
    calc
      _ = (2 : ℚ)^g * (PEqualNP.Outside.L_pcx_737.board H w).permanent := by rw [hb]
      _ = _ := he w
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a _
        rw [hd (mask a), PEqualNP.Outside.L_pcx_737.boolSign_rat,
          PEqualNP.Outside.L_pcx_737.ite_decider]
  · intro m rows left right F P Q levels hm hd hleft hw hF hP hQ hD hH hrel hlevels
    rw [PEqualNP.Outside.L_pcx_737.fin_decider n] at hw hF hP hQ hrel hlevels ⊢
    rw [PEqualNP.Outside.L_pcx_737.prod_decider n] at hF hD hH hrel hlevels
    exact PEqualNP.Outside.L_pcx_737.matching_bound n g m H mask neg he
      rows left right (Finset.univ \ (left ∪ right)) F P Q levels rfl hm hd hleft hw
      hF hP hQ hD hH hrel hlevels

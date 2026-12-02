import PEqualNP.Defs
import Mathlib

namespace PEqualNP.Outside.L_lib_7340

open Matrix

theorem skew_rank_even {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {n : ℕ}
    (S : Matrix (Fin n) (Fin n) F) (hS : ∀ i j, S j i = -S i j) : S.rank % 2 = 0 := by
  classical
  set r := S.rank with hr
  let W := LinearMap.range S.mulVecLin
  have hW : Module.finrank F W = r := rfl
  let e : W ≃ₗ[F] (Fin r → F) := LinearEquiv.ofFinrankEq W (Fin r → F) (by simp [hW])
  obtain ⟨g, hg⟩ := W.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype W)
  let X : Matrix (Fin n) (Fin r) F := LinearMap.toMatrix' (W.subtype ∘ₗ e.symm.toLinearMap)
  let L : Matrix (Fin r) (Fin n) F := LinearMap.toMatrix' (e.toLinearMap ∘ₗ g)
  have hgv : ∀ w : W, g (w : Fin n → F) = w := fun w => LinearMap.congr_fun hg w
  have hLX : L * X = 1 := by
    rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    congr 1
    ext v i
    simp [hgv]
  have hXLS : X * L * S = S := by
    have hv : ∀ v, X *ᵥ (L *ᵥ (S *ᵥ v)) = S *ᵥ v := by
      intro v
      have hm : S *ᵥ v ∈ W := ⟨v, rfl⟩
      have := hgv ⟨_, hm⟩
      simp only [X, L, LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply, Submodule.coe_subtype] at this ⊢
      rw [this]
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec]
    exact hv v
  have hT : Sᵀ = -S := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.neg_apply]
    exact hS i j
  let K := L * S * Lᵀ
  have hK : Kᵀ = -K := by
    simp only [K, Matrix.transpose_mul, Matrix.transpose_transpose, hT]
    simp [Matrix.mul_assoc]
  have hSK : S = X * K * Xᵀ := by
    have h1 : X * K * Xᵀ = S * (X * L)ᵀ := by
      rw [Matrix.transpose_mul]
      calc X * K * Xᵀ = (X * L * S) * (Lᵀ * Xᵀ) := by simp only [K, Matrix.mul_assoc]
        _ = S * (Lᵀ * Xᵀ) := by rw [hXLS]
    have h2' : S * (X * L)ᵀ = S := by
      have : (X * L * Sᵀ)ᵀ = S * (X * L)ᵀ := by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      rw [← this, hT, Matrix.mul_neg, hXLS, Matrix.transpose_neg, hT, neg_neg]
    rw [h1, h2']
  have hrK : K.rank = r := by
    apply le_antisymm
    · simpa using Matrix.rank_le_card_width K
    · calc r = (X * K * Xᵀ).rank := by rw [← hSK]
        _ ≤ (X * K).rank := Matrix.rank_mul_le_left _ _
        _ ≤ K.rank := Matrix.rank_mul_le_right _ _
  have hdet : K.det ≠ 0 := by
    have hs : Function.Surjective K.mulVec :=
      Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by simpa using hrK)
    have hu := (Matrix.mulVec_surjective_iff_isUnit.mp hs)
    exact ((Matrix.isUnit_iff_isUnit_det K).mp hu).ne_zero
  by_contra hodd
  have hodd' : Odd r := Nat.odd_iff.mpr (by omega)
  have hd : K.det = -K.det := by
    calc K.det = Kᵀ.det := (Matrix.det_transpose K).symm
      _ = (-K).det := by rw [hK]
      _ = -K.det := by rw [Matrix.det_neg]; simp [hodd'.neg_one_pow]
  apply hdet
  have : (2 : F) * K.det = 0 := by rw [two_mul]; nth_rewrite 1 [hd]; ring
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h h2
  · exact h


theorem npad_rank {F : Type} [Field F] (h2 : (2 : F) ≠ 0) (k : ℕ) :
    (Matrix.of (fun i j : Fin (3 + k) => if i.val < 3 ∧ j.val < 3 ∧ i ≠ j then (1 : F) else 0)).rank = 3 := by
  classical
  set N := Matrix.of (fun i j : Fin (3 + k) => if i.val < 3 ∧ j.val < 3 ∧ i ≠ j then (1 : F) else 0)
  apply le_antisymm
  · have h := Matrix.rank_le_card_of_support_subset N (Finset.univ.map (Fin.castAddEmb k)) (by
      intro i hi
      simp only [Finset.coe_map, Finset.coe_univ, Set.image_univ, Set.mem_range, Fin.castAddEmb_apply]
      by_contra hne
      apply hi
      have hi3 : ¬ i.val < 3 := by
        intro h3
        exact hne ⟨⟨i.val, h3⟩, Fin.ext rfl⟩
      funext j
      simp [N, Matrix.row, hi3])
    simpa using h
  · have hsub := Matrix.rank_submatrix_le N (Fin.castAdd k) (Fin.castAdd k)
    have hdet : (N.submatrix (Fin.castAdd k) (Fin.castAdd k)).det ≠ 0 := by
      rw [Matrix.det_fin_three]
      simp [N, Fin.ext_iff]
      intro h0
      apply h2
      linear_combination h0
    have := Matrix.rank_of_det_ne_zero hdet
    simp at this
    omega

end PEqualNP.Outside.L_lib_7340

open PEqualNP.Outside.L_lib_7340 in
theorem PEqualNP.Outside.L_lib_7340 : (((∀ {F : Type} [Field F], (2 : F) ≠ 0 → ∀ (k : ℕ), let Npad : Matrix (Fin (3 + k)) (Fin (3 + k)) F := Matrix.of (fun i j => if i.val < 3 ∧ j.val < 3 ∧ i ≠ j then (1 : F) else 0); Matrix.rank Npad = 3 ∧ (∀ (S : Matrix (Fin (3 + k)) (Fin (3 + k)) F), (∀ i j, S j i = -S i j) → Matrix.rank S % 2 = 0) ∧ (∀ (P Q S : Matrix (Fin (3 + k)) (Fin (3 + k)) F), Matrix.det P ≠ 0 → Matrix.det Q ≠ 0 → (∀ i j, S j i = -S i j) → P * Npad * Q ≠ S)) ∧ (∀ {R : Type} [CommRing R], (2 : R) = 0 → let N3 : Matrix (Fin 3) (Fin 3) R := Matrix.of (fun i j => if i = j then (0 : R) else 1); let u : Fin 3 → R := fun i => if i.val < 2 then 1 else 0; let v : Fin 3 → R := fun i => if 0 < i.val then 1 else 0; Matrix.det N3 = 0 ∧ (∀ i j : Fin 3, N3 i j = u i * v j + v i * u j) ∧ (∀ a b : ℕ, Finset.univ.sum (fun c : Fin 3 => u c ^ a * v c ^ b) = if (a = 0 ↔ b = 0) then (1 : R) else 0)))) := by
  refine ⟨?_, ?_⟩
  · intro F _ h2 k
    refine ⟨npad_rank h2 k, fun S hS => skew_rank_even h2 S hS, ?_⟩
    intro P Q S hP hQ hS heq
    have h1 := skew_rank_even h2 S hS
    rw [← heq, Matrix.rank_mul_eq_left_of_det_ne_zero _ _ hQ,
      Matrix.rank_mul_eq_right_of_det_ne_zero _ _ hP, npad_rank h2 k] at h1
    omega
  · intro R _ h2
    have h11 : (1 : R) + 1 = 0 := by rw [one_add_one_eq_two, h2]
    refine ⟨?_, ?_, ?_⟩
    · rw [Matrix.det_fin_three]
      simp
      exact h11
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [h11]
    · intro a b
      rw [Fin.sum_univ_three]
      rcases Nat.eq_zero_or_pos a with ha | ha <;> rcases Nat.eq_zero_or_pos b with hb | hb
      · subst ha; subst hb; simp
        rw [h11]
      · subst ha; simp [hb.ne', zero_pow hb.ne']
        exact h11
      · subst hb; simp [ha.ne', zero_pow ha.ne']
        exact h11
      · simp [ha.ne', hb.ne', zero_pow ha.ne', zero_pow hb.ne']

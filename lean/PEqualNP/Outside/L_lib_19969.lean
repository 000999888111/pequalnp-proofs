import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

theorem PEqualNP.Outside.L_lib_19969 :
(∀ eta D R S : ℤ, 0 < D → 0 < S → 0 < eta → eta ≤ D → 0 < R →
  (eta * R < (3 * D - eta) * S ↔ eta * (S + R) < 3 * D * S)) ∧
(∀ eta1 eta2 D : ℤ, 0 < D → 0 < eta1 → eta1 < eta2 → eta2 ≤ D →
  eta1 * (3 * D - eta2) < eta2 * (3 * D - eta1)) ∧
(∀ eta D R L S : ℤ, 0 < D → 0 < S → 0 < eta → eta ≤ D → 0 < R → 0 ≤ L → L ≤ R →
  eta * L ≤ eta * R ∧
  (eta * R ≤ (3 * D - eta) * S → eta * L ≤ (3 * D - eta) * S) ∧
  ((3 * D - eta) * S < eta * L → (3 * D - eta) * S < eta * R)) ∧
((895 : ℤ) * (100 + 235) < 3 * 1000 * 100 ∧ 3 * 1000 * 100 < (896 : ℤ) * (100 + 235)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro eta D R S _ _ _ _ _
    constructor <;> intro h <;> nlinarith only [h]
  · intro eta1 eta2 D hD _ hlt _
    have h : 0 < (3 * D) * (eta2 - eta1) :=
      mul_pos (mul_pos (by norm_num) hD) (sub_pos.mpr hlt)
    nlinarith only [h]
  · intro eta D R L S _ _ heta _ _ _ hLR
    have h := mul_le_mul_of_nonneg_left hLR heta.le
    exact ⟨h, fun hR => h.trans hR, fun hL => hL.trans_le h⟩
  · norm_num

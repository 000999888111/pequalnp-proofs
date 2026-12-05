import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_311 : (
  ∀ (ε a p q u v : ℚ),
    0 ≤ p → 0 ≤ q → 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 →
    |a| ≤ ε → |a + p - q| ≤ ε → |a + p * u - q * v| ≤ ε →
    |p - q| ≤ 2 * ε ∧ max p q * |u - v| ≤ 2 * ε
  ) := by
  intro ε a p q u v hp hq hu0 hu1 hv0 hv1 h1 h2 h3
  rw [abs_le] at h1 h2 h3
  obtain ⟨h1l, h1r⟩ := h1
  obtain ⟨h2l, h2r⟩ := h2
  obtain ⟨h3l, h3r⟩ := h3
  have hv1' : (0:ℚ) ≤ 1 - v := by linarith
  have hu1' : (0:ℚ) ≤ 1 - u := by linarith

  have pA : p * (u - v) ≤ 2 * ε := by
    nlinarith [mul_nonneg hv1' (by linarith : (0:ℚ) ≤ a + ε), mul_nonneg hv0 (by linarith : (0:ℚ) ≤ a + p - q + ε)]
  have pB : -(2 * ε) ≤ p * (u - v) := by
    nlinarith [mul_nonneg hv1' (by linarith : (0:ℚ) ≤ ε - a), mul_nonneg hv0 (by linarith : (0:ℚ) ≤ ε - (a + p - q))]
  have qA : q * (u - v) ≤ 2 * ε := by
    nlinarith [mul_nonneg hu1' (by linarith : (0:ℚ) ≤ a + ε), mul_nonneg hu0 (by linarith : (0:ℚ) ≤ a + p - q + ε)]
  have qB : -(2 * ε) ≤ q * (u - v) := by
    nlinarith [mul_nonneg hu1' (by linarith : (0:ℚ) ≤ ε - a), mul_nonneg hu0 (by linarith : (0:ℚ) ≤ ε - (a + p - q))]
  have hP : p * |u - v| ≤ 2 * ε := by
    rcases le_total v u with h | h
    · rw [abs_of_nonneg (by linarith : (0:ℚ) ≤ u - v)]
      exact pA
    · rw [abs_of_nonpos (by linarith : u - v ≤ 0)]
      linarith
  have hQ : q * |u - v| ≤ 2 * ε := by
    rcases le_total v u with h | h
    · rw [abs_of_nonneg (by linarith : (0:ℚ) ≤ u - v)]
      exact qA
    · rw [abs_of_nonpos (by linarith : u - v ≤ 0)]
      linarith
  refine ⟨?_, ?_⟩
  · rw [abs_le]
    constructor <;> linarith
  · rw [max_mul_of_nonneg _ _ (abs_nonneg _)]
    exact max_le hP hQ

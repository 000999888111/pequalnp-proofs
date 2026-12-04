import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_18547 : (∀ g1 g2 x y : ℤ, 0 < g1 → g1 < g2 →
  g1 * g1 * (x * x + g2 * g2) ≤ g2 * g2 * (x * x + g1 * g1) ∧
  (g1 * g1 * (x * x + g2 * g2) = g2 * g2 * (x * x + g1 * g1) ↔ x = 0) ∧
  (g1 * g1 * (x * x + g2 * g2) < g2 * g2 * (x * x + g1 * g1) ↔ x ≠ 0) ∧
  (x * x < y * y → (x * x + g1 * g1) * (y * y + g2 * g2) < (x * x + g2 * g2) * (y * y + g1 * g1))) := by
  intro g1 g2 x y h1 h2
  have hd : 0 < g2 * g2 - g1 * g1 := by nlinarith
  have key : g2 * g2 * (x * x + g1 * g1) - g1 * g1 * (x * x + g2 * g2) = x * x * (g2 * g2 - g1 * g1) := by ring
  have hx2 : 0 ≤ x * x := mul_self_nonneg x
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [mul_nonneg hx2 hd.le]
  · constructor
    · intro h
      have h0 : x * x * (g2 * g2 - g1 * g1) = 0 := by linarith
      rcases mul_eq_zero.mp h0 with h' | h'
      · exact mul_self_eq_zero.mp h'
      · linarith
    · intro h
      subst h
      ring
  · constructor
    · intro h hx
      subst hx
      nlinarith
    · intro hx
      have hxx : 0 < x * x := mul_self_pos.mpr hx
      nlinarith [mul_pos hxx hd]
  · intro hxy
    have key2 : (x * x + g2 * g2) * (y * y + g1 * g1) - (x * x + g1 * g1) * (y * y + g2 * g2) = (y * y - x * x) * (g2 * g2 - g1 * g1) := by ring
    nlinarith [mul_pos (sub_pos.mpr hxy) hd]

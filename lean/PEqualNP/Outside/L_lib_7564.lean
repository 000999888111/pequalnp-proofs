import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7564


end PEqualNP.Outside.L_lib_7564

theorem PEqualNP.Outside.L_lib_7564 : (∀ (a b : ℚ),
  (a ^ 2 + 3 * b ^ 2) ^ 3 - (a * (a ^ 2 - 9 * b ^ 2)) ^ 2 =
    27 * b ^ 2 * (a ^ 2 - b ^ 2) ^ 2 ∧
  (a ^ 2 + 3 * b ^ 2 = 4 →
    8 - a * (a ^ 2 - 9 * b ^ 2) = 4 * (2 - a) * (a + 1) ^ 2 ∧
    a * (a ^ 2 - 9 * b ^ 2) ≤ 8 ∧
    (a * (a ^ 2 - 9 * b ^ 2) = 8 ↔
      (a = 2 ∧ b = 0) ∨ (a = -1 ∧ b = 1) ∨ (a = -1 ∧ b = -1)))) := by
  intro a b
  refine ⟨by ring, fun h => ?_⟩
  have e : 8 - a * (a ^ 2 - 9 * b ^ 2) = 4 * (2 - a) * (a + 1) ^ 2 := by
    have hb : 9 * b ^ 2 = 3 * (4 - a ^ 2) := by linarith
    rw [hb]; ring
  have ha : a ≤ 2 := by
    by_contra hc
    push_neg at hc
    nlinarith [sq_nonneg b]
  refine ⟨e, ?_, ?_⟩
  · have h0 : 0 ≤ 4 * (2 - a) * (a + 1) ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg _)
    linarith
  · constructor
    · intro h8
      have z : 4 * (2 - a) * (a + 1) ^ 2 = 0 := by linarith
      rcases mul_eq_zero.mp z with h1 | h1
      · have a2 : a = 2 := by linarith
        have b0 : b ^ 2 = 0 := by rw [a2] at h; linarith
        exact Or.inl ⟨a2, pow_eq_zero_iff (two_ne_zero) |>.mp b0⟩
      · have a1 : a = -1 := by
          have := pow_eq_zero_iff (two_ne_zero) |>.mp h1
          linarith
        have b1 : (b - 1) * (b + 1) = 0 := by rw [a1] at h; linarith
        rcases mul_eq_zero.mp b1 with h2 | h2
        · exact Or.inr (Or.inl ⟨a1, by linarith⟩)
        · exact Or.inr (Or.inr ⟨a1, by linarith⟩)
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

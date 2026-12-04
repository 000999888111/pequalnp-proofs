import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_18539 : (∀ a b r y gamma : ℤ, 0 < gamma → gamma ≤ y →
  let D : ℤ := r * r + y * y;
  let nr : ℤ := a * D - b * b * r;
  let ny : ℤ := gamma * D + b * b * y;
  0 < D ∧
  gamma * D ≤ ny ∧
  (gamma * D < ny ↔ b ≠ 0) ∧
  0 < ny ∧
  0 < nr * nr + ny * ny ∧
  r * nr - y * ny = D * (a * r - gamma * y - b * b) ∧
  r * ny + y * nr = D * (a * y + gamma * r)) := by
  intro a b r y gamma hg hy
  dsimp only
  have hy0 : 0 < y := lt_of_lt_of_le hg hy
  have hD : 0 < r * r + y * y := by nlinarith [mul_self_nonneg r, mul_pos hy0 hy0]
  have hb : 0 ≤ b * b * y := mul_nonneg (mul_self_nonneg b) hy0.le
  have hgD : 0 < gamma * (r * r + y * y) := mul_pos hg hD
  have hny : 0 < gamma * (r * r + y * y) + b * b * y := by linarith
  refine ⟨hD, by linarith, ?_, hny, ?_, by ring, by ring⟩
  · constructor
    · intro h hb0
      subst hb0
      simp at h
    · intro hb0
      have hbb : 0 < b * b := mul_self_pos.mpr hb0
      nlinarith [mul_pos hbb hy0]
  · nlinarith [mul_self_nonneg (a * (r * r + y * y) - b * b * r), mul_pos hny hny]

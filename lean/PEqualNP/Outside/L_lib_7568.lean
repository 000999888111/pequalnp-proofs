import Mathlib

theorem PEqualNP.Outside.L_lib_7568 :
    (∀ (d M L E : ℚ), L < M → -(d / 2) ≤ L * E + M * (1 - E) →
      E ≤ (M + d / 2) / (M - L)) ∧
    ((4 : ℚ) + (5 : ℚ) / 2) / ((4 : ℚ) - (-(19 : ℚ) / 5)) = (5 : ℚ) / 6 ∧
    ((5 : ℚ) / 6) < 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro d M L E hLM h
    apply (le_div_iff₀ (sub_pos.mpr hLM)).2
    calc
      E * (M - L) = M - (L * E + M * (1 - E)) := by ring
      _ ≤ M + d / 2 := by linarith only [h]
  · norm_num
  · norm_num

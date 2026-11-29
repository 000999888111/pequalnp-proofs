import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_161

theorem mono (a s : ℝ) (m j : ℕ) : Polynomial.X ^ 2 * Polynomial.derivative ((Polynomial.C a * Polynomial.X ^ m : Polynomial ℝ) * Polynomial.derivative (Polynomial.X ^ j : Polynomial ℝ) - Polynomial.derivative (Polynomial.C a * Polynomial.X ^ m : Polynomial ℝ) * Polynomial.X ^ j) + Polynomial.C (1 - (m : ℝ) - s) * Polynomial.X * ((Polynomial.C a * Polynomial.X ^ m : Polynomial ℝ) * Polynomial.derivative (Polynomial.X ^ j : Polynomial ℝ) - Polynomial.derivative (Polynomial.C a * Polynomial.X ^ m : Polynomial ℝ) * Polynomial.X ^ j) = Polynomial.C (((j : ℝ) - (m : ℝ)) * ((j : ℝ) - s)) * (Polynomial.C a * Polynomial.X ^ m : Polynomial ℝ) * Polynomial.X ^ j := by
  rcases m with _ | _ | m <;> rcases j with _ | _ | j <;>
    simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C,
      Polynomial.derivative_X_pow, Polynomial.derivative_X, Polynomial.derivative_one,
      Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_tsub_cancel_right, pow_zero, pow_one,
      map_sub, map_mul, map_add, map_one, map_zero, zero_mul, mul_zero, zero_add, add_zero,
      sub_zero, Polynomial.derivative_zero, Polynomial.derivative_add, mul_one, one_mul,
      sub_self] <;>
    ring

theorem main (a b : ℝ) (m n j : ℕ) : Polynomial.X ^ 2 * Polynomial.derivative ((Polynomial.C a * Polynomial.X ^ m + Polynomial.C b * Polynomial.X ^ n : Polynomial ℝ) * Polynomial.derivative (Polynomial.X ^ j : Polynomial ℝ) - Polynomial.derivative (Polynomial.C a * Polynomial.X ^ m + Polynomial.C b * Polynomial.X ^ n : Polynomial ℝ) * Polynomial.X ^ j) + Polynomial.C (1 - (m : ℝ) - (n : ℝ)) * Polynomial.X * ((Polynomial.C a * Polynomial.X ^ m + Polynomial.C b * Polynomial.X ^ n : Polynomial ℝ) * Polynomial.derivative (Polynomial.X ^ j : Polynomial ℝ) - Polynomial.derivative (Polynomial.C a * Polynomial.X ^ m + Polynomial.C b * Polynomial.X ^ n : Polynomial ℝ) * Polynomial.X ^ j) = Polynomial.C (((j : ℝ) - (m : ℝ)) * ((j : ℝ) - (n : ℝ))) * (Polynomial.C a * Polynomial.X ^ m + Polynomial.C b * Polynomial.X ^ n : Polynomial ℝ) * Polynomial.X ^ j := by
  have h1 := mono a (n : ℝ) m j
  have h2 := mono b (m : ℝ) n j
  have e1 : (1 - (n : ℝ) - (m : ℝ)) = 1 - (m : ℝ) - (n : ℝ) := by ring
  have e2 : ((j : ℝ) - (n : ℝ)) * ((j : ℝ) - (m : ℝ)) = ((j : ℝ) - (m : ℝ)) * ((j : ℝ) - (n : ℝ)) := by ring
  rw [e1, e2] at h2
  simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_add] at h1 h2 ⊢
  linear_combination h1 + h2

end PEqualNP.Outside.L_gct_161

theorem PEqualNP.Outside.L_gct_161 : ∀ (a b : ℝ) (m n j : ℕ), Polynomial.X ^ 2 * Polynomial.derivative ((Polynomial.C a * Polynomial.X ^ m + Polynomial.C b * Polynomial.X ^ n : Polynomial ℝ) * Polynomial.derivative (Polynomial.X ^ j : Polynomial ℝ) - Polynomial.derivative (Polynomial.C a * Polynomial.X ^ m + Polynomial.C b * Polynomial.X ^ n : Polynomial ℝ) * Polynomial.X ^ j) + Polynomial.C (1 - (m : ℝ) - (n : ℝ)) * Polynomial.X * ((Polynomial.C a * Polynomial.X ^ m + Polynomial.C b * Polynomial.X ^ n : Polynomial ℝ) * Polynomial.derivative (Polynomial.X ^ j : Polynomial ℝ) - Polynomial.derivative (Polynomial.C a * Polynomial.X ^ m + Polynomial.C b * Polynomial.X ^ n : Polynomial ℝ) * Polynomial.X ^ j) = Polynomial.C (((j : ℝ) - (m : ℝ)) * ((j : ℝ) - (n : ℝ))) * (Polynomial.C a * Polynomial.X ^ m + Polynomial.C b * Polynomial.X ^ n : Polynomial ℝ) * Polynomial.X ^ j :=
  PEqualNP.Outside.L_gct_161.main

import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_172

theorem main (a : ℕ) (p q : Polynomial ℝ) : (Polynomial.X ^ a * (Polynomial.C (a : ℝ) * p - Polynomial.X * Polynomial.derivative p)) * Polynomial.derivative (Polynomial.X * (p * Polynomial.derivative q - Polynomial.derivative p * q)) - Polynomial.derivative (Polynomial.X ^ a * (Polynomial.C (a : ℝ) * p - Polynomial.X * Polynomial.derivative p)) * (Polynomial.X * (p * Polynomial.derivative q - Polynomial.derivative p * q)) = - (Polynomial.X ^ a * p * ((Polynomial.C (a : ℝ) * p - Polynomial.X * Polynomial.derivative p) * Polynomial.derivative (Polynomial.C (a : ℝ) * q - Polynomial.X * Polynomial.derivative q) - Polynomial.derivative (Polynomial.C (a : ℝ) * p - Polynomial.X * Polynomial.derivative p) * (Polynomial.C (a : ℝ) * q - Polynomial.X * Polynomial.derivative q))) := by
  rcases a with _ | k
  · simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
      Polynomial.derivative_X, Polynomial.derivative_C, Nat.cast_zero, map_zero, pow_zero,
      Polynomial.derivative_one]
    ring
  · simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
      Polynomial.derivative_X, Polynomial.derivative_C, Nat.cast_add, Nat.cast_one, add_tsub_cancel_right, map_add, map_one]
    ring

end PEqualNP.Outside.L_gct_172

theorem PEqualNP.Outside.L_gct_172 : ∀ (a : ℕ) (p q : Polynomial ℝ), (Polynomial.X ^ a * (Polynomial.C (a : ℝ) * p - Polynomial.X * Polynomial.derivative p)) * Polynomial.derivative (Polynomial.X * (p * Polynomial.derivative q - Polynomial.derivative p * q)) - Polynomial.derivative (Polynomial.X ^ a * (Polynomial.C (a : ℝ) * p - Polynomial.X * Polynomial.derivative p)) * (Polynomial.X * (p * Polynomial.derivative q - Polynomial.derivative p * q)) = - (Polynomial.X ^ a * p * ((Polynomial.C (a : ℝ) * p - Polynomial.X * Polynomial.derivative p) * Polynomial.derivative (Polynomial.C (a : ℝ) * q - Polynomial.X * Polynomial.derivative q) - Polynomial.derivative (Polynomial.C (a : ℝ) * p - Polynomial.X * Polynomial.derivative p) * (Polynomial.C (a : ℝ) * q - Polynomial.X * Polynomial.derivative q))) :=
  PEqualNP.Outside.L_gct_172.main

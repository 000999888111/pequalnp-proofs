import PEqualNP.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

theorem PEqualNP.Outside.L_gct_132 : (∏ j ∈ Finset.range 6, (Polynomial.X - Polynomial.C ((j : ℤ) + 1))) ∣ ((360 - 342 * Polynomial.X + 42 * Polynomial.X ^ 3 : Polynomial ℤ) ^ 2 - (119 * Polynomial.X ^ 2 - 60 * Polynomial.X ^ 3 + Polynomial.X ^ 4) ^ 2) ∧ ((360 - 342 * Polynomial.X + 42 * Polynomial.X ^ 3 : Polynomial ℤ) ^ 2 - (119 * Polynomial.X ^ 2 - 60 * Polynomial.X ^ 3 + Polynomial.X ^ 4) ^ 2) ≠ 0 := by
  constructor
  · refine ⟨-(Polynomial.X ^ 2) + 99 * Polynomial.X + 180, ?_⟩
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.cast_zero, Nat.cast_succ, zero_add, Polynomial.C_1, map_zero, map_add]
    ring
  · intro h
    have e := congrArg (Polynomial.eval (0 : ℤ)) h
    norm_num at e

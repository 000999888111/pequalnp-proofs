import Mathlib
import PEqualNP.Defs


theorem PEqualNP.Outside.L_gct_146 : ∃ x : Fin 6 → ℚ, StrictMono x ∧ (∀ i, 0 < x i) ∧ ∀ i : Fin 5, Polynomial.eval (x i.castSucc) (-Polynomial.X ^ 6 + Polynomial.C (2 * 10 ^ 8) * Polynomial.X ^ 5 - Polynomial.C (10 ^ 16) * Polynomial.X ^ 4 + Polynomial.C (10 ^ 24) * (Polynomial.X - 1) ^ 2 : Polynomial ℚ) * Polynomial.eval (x i.succ) (-Polynomial.X ^ 6 + Polynomial.C (2 * 10 ^ 8) * Polynomial.X ^ 5 - Polynomial.C (10 ^ 16) * Polynomial.X ^ 4 + Polynomial.C (10 ^ 24) * (Polynomial.X - 1) ^ 2 : Polynomial ℚ) < 0 :=
  by
    refine ⟨![1 / 2, 1, 2, 10 ^ 5, 10 ^ 8, 10 ^ 9], ?_, ?_, ?_⟩
    · refine Fin.strictMono_iff_lt_succ.2 ?_
      intro i
      fin_cases i <;> norm_num [Fin.succ, Fin.castSucc]
    · intro i
      fin_cases i <;> norm_num
    · intro i
      fin_cases i <;> norm_num [Fin.succ, Fin.castSucc]

import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_147_aux

open Polynomial

noncomputable def Q : Polynomial ℤ := 3249*X^28 + 51984*X^27 + 367880*X^26 + 1670896*X^25 + 5646720*X^24 + 15329584*X^23 + 34985690*X^22 + 69133968*X^21 + 120770346*X^20 + 189412368*X^19 + 269857152*X^18 + 352364880*X^17 + 424439765*X^16 + 473750560*X^15 + 491286876*X^14 + 473750560*X^13 + 424439765*X^12 + 352364880*X^11 + 269857152*X^10 + 189412368*X^9 + 120770346*X^8 + 69133968*X^7 + 34985690*X^6 + 15329584*X^5 + 5646720*X^4 + 1670896*X^3 + 367880*X^2 + 51984*X + 3249

theorem key : (-Polynomial.C 57 + Polynomial.C 912 * Polynomial.X ^ 5 - Polynomial.C 969 * Polynomial.X ^ 6 + Polynomial.C 969 * Polynomial.X ^ 16 - Polynomial.C 912 * Polynomial.X ^ 17 + Polynomial.C 57 * Polynomial.X ^ 22 : Polynomial ℤ) ^ 2 - (Polynomial.C 272 * Polynomial.X - Polynomial.C 374 * Polynomial.X ^ 2 + Polynomial.C 646 * Polynomial.X ^ 10 - Polynomial.C 646 * Polynomial.X ^ 12 + Polynomial.C 374 * Polynomial.X ^ 20 - Polynomial.C 272 * Polynomial.X ^ 21 : Polynomial ℤ) ^ 2 = (X - 1) ^ 16 * Q := by
  simp only [map_ofNat, Q]
  ring

theorem Q1 : Q.eval 1 = 4406856960 := by
  simp [Q]

end PEqualNP.Outside.L_gct_147_aux

open PEqualNP.Outside.L_gct_147_aux in
theorem PEqualNP.Outside.L_gct_147 : (Polynomial.X - 1 : Polynomial ℤ) ^ 16 ∣ (-Polynomial.C 57 + Polynomial.C 912 * Polynomial.X ^ 5 - Polynomial.C 969 * Polynomial.X ^ 6 + Polynomial.C 969 * Polynomial.X ^ 16 - Polynomial.C 912 * Polynomial.X ^ 17 + Polynomial.C 57 * Polynomial.X ^ 22 : Polynomial ℤ) ^ 2 - (Polynomial.C 272 * Polynomial.X - Polynomial.C 374 * Polynomial.X ^ 2 + Polynomial.C 646 * Polynomial.X ^ 10 - Polynomial.C 646 * Polynomial.X ^ 12 + Polynomial.C 374 * Polynomial.X ^ 20 - Polynomial.C 272 * Polynomial.X ^ 21 : Polynomial ℤ) ^ 2 ∧ ¬ (Polynomial.X - 1 : Polynomial ℤ) ^ 17 ∣ (-Polynomial.C 57 + Polynomial.C 912 * Polynomial.X ^ 5 - Polynomial.C 969 * Polynomial.X ^ 6 + Polynomial.C 969 * Polynomial.X ^ 16 - Polynomial.C 912 * Polynomial.X ^ 17 + Polynomial.C 57 * Polynomial.X ^ 22 : Polynomial ℤ) ^ 2 - (Polynomial.C 272 * Polynomial.X - Polynomial.C 374 * Polynomial.X ^ 2 + Polynomial.C 646 * Polynomial.X ^ 10 - Polynomial.C 646 * Polynomial.X ^ 12 + Polynomial.C 374 * Polynomial.X ^ 20 - Polynomial.C 272 * Polynomial.X ^ 21 : Polynomial ℤ) ^ 2 := by
  rw [key]
  refine ⟨dvd_mul_right _ _, ?_⟩
  rintro ⟨r, hr⟩
  have hne : ((Polynomial.X - 1 : Polynomial ℤ) ^ 16) ≠ 0 :=
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero 1)
  have h2 : Q = (Polynomial.X - 1) * r := by
    apply mul_left_cancel₀ hne
    rw [hr]
    ring
  have h3 := congrArg (Polynomial.eval 1) h2
  rw [Q1] at h3
  simp at h3

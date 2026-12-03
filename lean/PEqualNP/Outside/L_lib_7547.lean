import Mathlib

theorem PEqualNP.Outside.L_lib_7547 :
    ∀ {R : Type} [CommRing R] (f q : Polynomial R) (d : ℕ),
      f = q * ((Polynomial.X : Polynomial R) ^ 2 - 1) →
      (∀ k : ℕ, d + 2 < k → f.coeff k = 0) →
      q.coeff d = f.coeff (d + 2) ∧ (∀ k : ℕ, d < k → q.coeff k = 0) ∧ q.coeff 0 = -f.coeff 0 := by
  intro R _ f q d hf hvanish
  have hf' : f = q * (Polynomial.X : Polynomial R) ^ 2 - q := by
    simpa only [mul_sub, mul_one] using hf
  have hshift (k : ℕ) : f.coeff (k + 2) = q.coeff k - q.coeff (k + 2) := by
    rw [hf', Polynomial.coeff_sub, Polynomial.coeff_mul_X_pow]
  have htail (k : ℕ) (hk : d < k) : q.coeff k = 0 := by
    by_cases hq : q = 0
    · simp [hq]
    have hdeg : q.natDegree ≤ d := by
      by_contra h
      have hfzero := hvanish (q.natDegree + 2) (by omega)
      have hqzero : q.coeff (q.natDegree + 2) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hshift, hqzero, sub_zero, Polynomial.coeff_natDegree] at hfzero
      exact (Polynomial.leadingCoeff_ne_zero.mpr hq) hfzero
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hk)
  refine ⟨?_, htail, ?_⟩
  · rw [hshift, htail (d + 2) (by omega), sub_zero]
  · simp [hf', Polynomial.coeff_sub, Polynomial.coeff_mul_X_pow']

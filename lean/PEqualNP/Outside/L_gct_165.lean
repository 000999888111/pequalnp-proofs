import Mathlib
import PEqualNP.Defs

open MvPolynomial in
theorem PEqualNP.Outside.L_gct_165 : ∀ (d q : ℕ) (l : Fin d → Fin 3 × Fin q → ℂ), (∀ (ε : ℂ) (u : Fin d → ℂ), ∑ j, (ε + ∑ k, u k * l k (0, j)) * (ε + ∑ k, u k * l k (1, j)) * (ε + ∑ k, u k * l k (2, j)) = (q : ℂ) * ε ^ 3) → ∀ (S : Type) [CommRing S] [Algebra ℂ S] (ε : S) (u : Fin d → S), ∑ j, (ε + ∑ k, algebraMap ℂ S (l k (0, j)) * u k) * (ε + ∑ k, algebraMap ℂ S (l k (1, j)) * u k) * (ε + ∑ k, algebraMap ℂ S (l k (2, j)) * u k) = (q : S) * ε ^ 3 := by
  intro d q l h S _ _ ε u
  let P : MvPolynomial (Option (Fin d)) ℂ :=
    (∑ j, (X none + ∑ k, C (l k (0, j)) * X (some k)) * (X none + ∑ k, C (l k (1, j)) * X (some k)) *
      (X none + ∑ k, C (l k (2, j)) * X (some k))) - C (q : ℂ) * X none ^ 3
  have hP : P = 0 := by
    apply MvPolynomial.funext
    intro x
    simp only [P, map_sub, map_sum, map_mul, map_add, eval_X, eval_C, map_pow, map_zero]
    have := h (x none) (fun k => x (some k))
    simp only [mul_comm (x (some _))] at this
    rw [this, sub_self]
  have h2 := congrArg (aeval (fun o : Option (Fin d) => Option.elim o ε u)) hP
  simp only [P, map_sub, map_sum, map_mul, map_add, aeval_X, aeval_C, map_pow, map_zero,
    Option.elim, map_natCast] at h2
  exact sub_eq_zero.1 h2

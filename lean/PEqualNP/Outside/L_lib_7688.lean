import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.List.Induction

namespace PEqualNP.Outside.L_lib_7688

private lemma foldl_coeff_eq_zero {R : Type} [CommRing R] {n : ℕ}
    (p : MvPolynomial (Fin n) R) (vs : List (Fin n)) (m : Fin n →₀ ℕ)
    (h : p.totalDegree < vs.length + m.sum (fun _ e => e)) :
    (vs.foldl (fun q i => MvPolynomial.pderiv i q) p).coeff m = 0 := by
  induction vs using List.reverseRecOn generalizing m with
  | nil =>
      exact MvPolynomial.coeff_eq_zero_of_totalDegree_lt (by simpa [Finsupp.sum] using h)
  | append_singleton vs i ih =>
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, MvPolynomial.coeff_pderiv]
      rw [ih (m + Finsupp.single i 1), zero_mul]
      simpa [Finsupp.sum_add_index', Finsupp.sum_single_index, add_assoc, add_comm, add_left_comm]
        using h

end PEqualNP.Outside.L_lib_7688

theorem PEqualNP.Outside.L_lib_7688 :
    ∀ {R : Type} [CommRing R] (n : ℕ) (vs : List (Fin n)) (p : MvPolynomial (Fin n) R),
      p.totalDegree < vs.length →
      vs.foldl (fun q i => MvPolynomial.pderiv i q) p = 0 := by
  intro R _ n vs p h
  apply MvPolynomial.ext
  intro m
  rw [MvPolynomial.coeff_zero]
  exact PEqualNP.Outside.L_lib_7688.foldl_coeff_eq_zero p vs m
    (h.trans_le (Nat.le_add_right _ _))

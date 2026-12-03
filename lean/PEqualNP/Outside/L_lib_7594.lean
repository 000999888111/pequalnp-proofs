import Mathlib

theorem PEqualNP.Outside.L_lib_7594 :
    ∀ {R : Type} [CommRing R] [IsDomain R] (k : ℕ) (u v : Fin k → R),
      (∀ j : Fin k, u j ^ 2 = 1) →
      (∀ j : Fin k, v j ^ 2 = 1) →
      Finset.univ.sum (fun j : Fin k => u j + v j) ≠ 0 →
      Finset.univ.prod (fun j : Fin k => (1 - u j * v j)) = 0 := by
  intro R _ _ k u v hu hv hsum
  by_contra hprod
  apply hsum
  apply Finset.sum_eq_zero
  intro j hj
  have hfactor : 1 - u j * v j ≠ 0 := by
    intro hz
    exact hprod (Finset.prod_eq_zero hj hz)
  have hmul : (u j + v j) * (1 - u j * v j) = 0 := by
    linear_combination -(v j) * hu j - (u j) * hv j
  exact (mul_eq_zero.mp hmul).resolve_right hfactor

import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7501 : (∀ {R : Type} [CommRing R] (u v w : Fin 3 → R),
  u 0 + u 1 + u 2 = 1 →
  v 0 + v 1 + v 2 = 1 →
  w 0 + w 1 + w 2 = 1 →
  (∀ c : Fin 3, u c * u c = u c) →
  (∀ c : Fin 3, v c * v c = v c) →
  (∀ c : Fin 3, w c * w c = w c) →
  let E : (Fin 3 → R) → (Fin 3 → R) → R := fun p q => p 0 * q 0 + p 1 * q 1 + p 2 * q 2
  1 - E u v - E u w + E v w =
    Finset.univ.sum (fun a : Fin 3 =>
      Finset.univ.sum (fun b : Fin 3 =>
        Finset.univ.sum (fun c : Fin 3 =>
          (if a = b then (0 : R) else if a = c then 0 else if b = c then 2 else 1) *
            (u a * v b * w c) ^ 2)))) := by
  intro R _ u v w hu hv hw hu' hv' hw'
  have key : ∀ a b c : Fin 3, (u a * v b * w c) ^ 2 = u a * v b * w c := by
    intro a b c
    rw [mul_pow, mul_pow, sq, sq, sq, hu', hv', hw']
  simp only [key]
  simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, if_true, if_false, zero_mul, one_mul,
    zero_add, add_zero]
  linear_combination (-(v 0 + v 1 + v 2) * (w 0 + w 1 + w 2) - (v 0 * w 0 + v 1 * w 1 + v 2 * w 2)) * hu
    + (-(w 0 + w 1 + w 2) + (u 0 * w 0 + u 1 * w 1 + u 2 * w 2)) * hv
    + (-1 + (u 0 * v 0 + u 1 * v 1 + u 2 * v 2)) * hw

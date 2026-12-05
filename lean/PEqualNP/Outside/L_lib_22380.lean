import PEqualNP.Defs
import Mathlib

namespace PEqualNP.Outside.L_lib_22380_aux

theorem triple_eq_zero (a : ZMod 3) : a + a + a = 0 := by
  have hthree : (3 : ZMod 3) = 0 := by decide
  calc
    a + a + a = (3 : ZMod 3) * a := by ring
    _ = 0 := by rw [hthree, zero_mul]

end PEqualNP.Outside.L_lib_22380_aux

theorem PEqualNP.Outside.L_lib_22380 : (∀ (n : ℕ) (adj : Fin n → Fin n → Prop) (forbid : Fin n → ZMod 3)
  (coeff : Fin n → Fin n → ZMod 3),
  (∀ u v : Fin n, coeff u v ≠ 0 → adj u v ∧ forbid u = forbid v) →
  ¬ (∀ x : Fin n → ZMod 3,
    (Finset.univ : Finset (Fin n)).sum (fun u =>
      (Finset.univ : Finset (Fin n)).sum (fun v =>
        coeff u v * (x u + x v + forbid u))) = 1)) := by
  intro n adj forbid coeff hsupport hall
  have hzero :
      (Finset.univ : Finset (Fin n)).sum (fun u =>
        (Finset.univ : Finset (Fin n)).sum (fun v =>
          coeff u v * (forbid u + forbid v + forbid u))) = 0 := by
    apply Finset.sum_eq_zero
    intro u _
    apply Finset.sum_eq_zero
    intro v _
    by_cases hcoeff : coeff u v = 0
    · rw [hcoeff, zero_mul]
    · have heq : forbid u = forbid v := (hsupport u v hcoeff).2
      rw [← heq, PEqualNP.Outside.L_lib_22380_aux.triple_eq_zero, mul_zero]
  exact zero_ne_one (hzero.symm.trans (hall forbid))

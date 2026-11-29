import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2129

theorem sum_eq (w p q c d : ℂ) (hw : w^2+w+1=0) :
    (p*1+q*1)*(c*1+d*1) + (p*w+q*w^2)*(c*w+d*w^2) + (p*w^2+q*w)*(c*w^2+d*w)
      = 3*(p*d+q*c) := by
  linear_combination ((p*c+q*d)*(w^2-w+1) + 2*(p*d+q*c)*(w-1)) * hw

theorem prod_eq (w p q c d : ℂ) (hw : w^2+w+1=0) :
    (p*1+q*1)*((p*w+q*w^2)*(p*w^2+q*w)) + (c*1+d*1)*((c*w+d*w^2)*(c*w^2+d*w))
      = p^3+q^3+c^3+d^3 := by
  linear_combination ((p+q)*((p^2+q^2)*(w-1) + p*q*(w^2-w+1))
    + (c+d)*((c^2+d^2)*(w-1) + c*d*(w^2-w+1))) * hw

end PEqualNP.Outside.L_lib_2129

open PEqualNP.Outside.L_lib_2129 in
theorem PEqualNP.Outside.L_lib_2129 : ∀ w p q c d : ℂ, w^2+w+1=0 → p*d-q*c ≠ 0 →
  let a : Fin 3 → ℂ := ![1,w,w^2]
  let b : Fin 3 → ℂ := ![1,w^2,w]
  let u := fun j => p*a j + q*b j
  let v := fun j => c*a j + d*b j
  ((∑ j, u j * v j) = 0 ∧ (∏ j, u j) + (∏ j, v j) = 0) ↔
    ∃ h k : ℂ, h ≠ 0 ∧ k ≠ 0 ∧ p ≠ 0 ∧ q=p*h ∧ c=p*k ∧
      d=-(p*k*h) ∧ (k^3-1)*h^3=k^3+1 := by
  intro w p q c d hw hdet a b u v
  have hS : (∑ j, u j * v j) = 3*(p*d+q*c) := by
    rw [← sum_eq w p q c d hw]
    simp [u, v, a, b, Fin.sum_univ_three]
  have hP : (∏ j, u j) + (∏ j, v j) = p^3+q^3+c^3+d^3 := by
    rw [← prod_eq w p q c d hw]
    simp [u, v, a, b, Fin.prod_univ_three]
    ring
  rw [hS, hP]
  constructor
  · rintro ⟨h1, h2⟩
    have hpd : p*d = -(q*c) := by linear_combination h1/3
    have hqc : q*c ≠ 0 := by
      intro h0; apply hdet; linear_combination hpd - 2*h0
    have hq : q ≠ 0 := left_ne_zero_of_mul hqc
    have hc : c ≠ 0 := right_ne_zero_of_mul hqc
    have hpd0 : p*d ≠ 0 := by rw [hpd]; exact neg_ne_zero.mpr hqc
    have hp : p ≠ 0 := left_ne_zero_of_mul hpd0
    have hq' : q = p*(q/p) := by field_simp
    have hc' : c = p*(c/p) := by field_simp
    have hd' : d = -(p*(c/p)*(q/p)) := by
      apply mul_left_cancel₀ hp
      rw [hpd]
      linear_combination (-1:ℂ) * (q*hc' + p*(c/p)*hq')
    refine ⟨q/p, c/p, div_ne_zero hq hp, div_ne_zero hc hp, hp, hq', hc', hd', ?_⟩
    rw [hq', hc', hd'] at h2
    apply mul_left_cancel₀ (pow_ne_zero 3 hp)
    linear_combination (-1:ℂ) * h2
  · rintro ⟨h, k, hh, hk, hp, rfl, rfl, rfl, hc⟩
    constructor
    · ring
    · linear_combination (-(p^3)) * hc

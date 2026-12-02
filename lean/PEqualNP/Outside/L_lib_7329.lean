import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7329

/-- The four-by-four transvection with entry `s` at position `(a, b)`. -/
def T {R : Type} [CommRing R] (a b : Fin 4) (s : R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of (fun r c : Fin 4 => (if r = c then (1 : R) else (0 : R)) + (if r = a ∧ c = b then s else (0 : R)))

theorem sq {R : Type} [CommRing R] (h2 : ∀ z : R, z + z = (0 : R)) (a b : Fin 4) (hab : a ≠ b) (s : R) :
    T a b s * T a b s = 1 := by
  ext i j
  fin_cases a <;> fin_cases b <;> simp at hab <;>
  fin_cases i <;> fin_cases j <;> simp [T, Matrix.mul_apply, Fin.sum_univ_four, h2]

theorem add03 {R : Type} [CommRing R] (s t : R) :
    T 0 3 s * T 0 3 t = T 0 3 (s + t) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [T, Matrix.mul_apply, Fin.sum_univ_four, add_comm]

theorem cm012 {R : Type} [CommRing R] (h2 : ∀ z : R, z + z = (0 : R)) (s t : R) :
    T 0 1 s * T 1 2 t * T 0 1 s * T 1 2 t = T 0 2 (s * t) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [T, Matrix.mul_apply, Fin.sum_univ_four, h2]

theorem cm123 {R : Type} [CommRing R] (h2 : ∀ z : R, z + z = (0 : R)) (s t : R) :
    T 1 2 s * T 2 3 t * T 1 2 s * T 2 3 t = T 1 3 (s * t) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [T, Matrix.mul_apply, Fin.sum_univ_four, h2]

theorem cm023 {R : Type} [CommRing R] (h2 : ∀ z : R, z + z = (0 : R)) (s t : R) :
    T 0 2 s * T 2 3 t * T 0 2 s * T 2 3 t = T 0 3 (s * t) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [T, Matrix.mul_apply, Fin.sum_univ_four, h2]

theorem cm013 {R : Type} [CommRing R] (h2 : ∀ z : R, z + z = (0 : R)) (s t : R) :
    T 0 1 s * T 1 3 t * T 0 1 s * T 1 3 t = T 0 3 (s * t) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [T, Matrix.mul_apply, Fin.sum_univ_four, h2]

end PEqualNP.Outside.L_lib_7329

open PEqualNP.Outside.L_lib_7329 in
theorem PEqualNP.Outside.L_lib_7329 : ∀ (R : Type) [CommRing R], (∀ z : R, z + z = (0 : R)) → ∀ (xa xb xc Lab Lbc : R),
  let transv (a b : Fin 4) (s : R) : Matrix (Fin 4) (Fin 4) R :=
    Matrix.of (fun r c : Fin 4 => (if r = c then (1 : R) else (0 : R)) + (if r = a ∧ c = b then s else (0 : R)))
  let comm (A B : Matrix (Fin 4) (Fin 4) R) : Matrix (Fin 4) (Fin 4) R := A * B * A * B
  let e01 : Matrix (Fin 4) (Fin 4) R := transv 0 1 xa
  let e12 : Matrix (Fin 4) (Fin 4) R := transv 1 2 xb
  let e23 : Matrix (Fin 4) (Fin 4) R := transv 2 3 xc
  let e02 : Matrix (Fin 4) (Fin 4) R := transv 0 2 Lab
  let e13 : Matrix (Fin 4) (Fin 4) R := transv 1 3 Lbc
  let C1 : Matrix (Fin 4) (Fin 4) R := comm e02 e23
  let C2 : Matrix (Fin 4) (Fin 4) R := comm e01 e13
  (e01 * e01 = 1 ∧ e12 * e12 = 1 ∧ e23 * e23 = 1 ∧ e02 * e02 = 1 ∧ e13 * e13 = 1) ∧
  (comm e01 e12 = transv 0 2 (xa * xb) ∧ comm e12 e23 = transv 1 3 (xb * xc)) ∧
  (C1 = transv 0 3 (Lab * xc) ∧ C2 = transv 0 3 (xa * Lbc)) ∧
  (C2 * C2 = 1 ∧ C1 * C2 = transv 0 3 (xc * Lab + xa * Lbc)) ∧
  ((Lab = xa * xb ∧ Lbc = xb * xc) → C1 * C2 = 1) := by
  intro R _ h2 xa xb xc Lab Lbc
  refine ⟨⟨sq h2 0 1 (by decide) xa, sq h2 1 2 (by decide) xb, sq h2 2 3 (by decide) xc,
    sq h2 0 2 (by decide) Lab, sq h2 1 3 (by decide) Lbc⟩, ⟨cm012 h2 xa xb, cm123 h2 xb xc⟩,
    ⟨cm023 h2 Lab xc, cm013 h2 xa Lbc⟩, ⟨?_, ?_⟩, ?_⟩
  · change T 0 1 xa * T 1 3 Lbc * T 0 1 xa * T 1 3 Lbc * (T 0 1 xa * T 1 3 Lbc * T 0 1 xa * T 1 3 Lbc) = 1
    rw [cm013 h2]
    exact sq h2 0 3 (by decide) _
  · change T 0 2 Lab * T 2 3 xc * T 0 2 Lab * T 2 3 xc * (T 0 1 xa * T 1 3 Lbc * T 0 1 xa * T 1 3 Lbc) = T 0 3 (xc * Lab + xa * Lbc)
    rw [cm023 h2, cm013 h2, add03, mul_comm Lab xc]
  · rintro ⟨rfl, rfl⟩
    change T 0 2 (xa * xb) * T 2 3 xc * T 0 2 (xa * xb) * T 2 3 xc * (T 0 1 xa * T 1 3 (xb * xc) * T 0 1 xa * T 1 3 (xb * xc)) = 1
    rw [cm023 h2, cm013 h2, add03]
    have e : xa * xb * xc + xa * (xb * xc) = 0 := by
      have := h2 (xa * xb * xc)
      linear_combination this
    rw [e]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [T]

import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7500 : (∀ {R : Type} [CommRing R] (n : ℕ) (a : Fin n → R) (x : Fin n → Fin 3 → R),
  (∀ i : Fin n, x i 0 + x i 1 + x i 2 = 1) →
  let S : Fin 3 → R := fun c => Finset.univ.sum (fun i : Fin n => a i * x i c)
  3 * (S 0 ^ 2 + S 1 ^ 2 + S 2 ^ 2) - (Finset.univ.sum a) ^ 2 =
    (S 0 - S 1) ^ 2 + (S 1 - S 2) ^ 2 + (S 2 - S 0) ^ 2) := by
  intro R _ n a x h S
  have hsum : Finset.univ.sum a = S 0 + S 1 + S 2 := by
    simp only [S, ← Finset.sum_add_distrib, ← mul_add, h, mul_one]
  rw [hsum]
  ring

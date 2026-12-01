import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_5263_aux

def bit (v : Bool) : ZMod 4 := if v then 1 else 0

theorem key (S : Finset (Fin 6 → Bool)) (w0 : ZMod 4) (w : Fin 6 → ZMod 4)
    (hS : ∀ p ∈ S, w0 + ∑ k, w k * bit (p k) = 0)
    (x : Fin 6 → Bool) (c : (Fin 6 → Bool) → ZMod 4)
    (h1 : ∑ p ∈ S, c p = 1) (h2 : ∀ k, ∑ p ∈ S, c p * bit (p k) = bit (x k)) :
    w0 + ∑ k, w k * bit (x k) = 0 := by
  have h0 : ∑ p ∈ S, c p * (w0 + ∑ k, w k * bit (p k)) = 0 :=
    Finset.sum_eq_zero (fun p hp => by rw [hS p hp, mul_zero])
  rw [← h0, Finset.sum_congr rfl (fun p _ => mul_add (c p) w0 _), Finset.sum_add_distrib,
    ← Finset.sum_mul, h1, one_mul]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [← h2 k, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun p _ => by ring)

end PEqualNP.Outside.L_lib_5263_aux

open PEqualNP.Outside.L_lib_5263_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_lib_5263 :
    let R : Finset (Fin 6 → Bool) := Finset.univ.filter (fun p => (∑ i : Fin 6, if p i then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 9, 18, 19, 20, 21, 42, 43, 44, 45, 54, 62} : Finset Nat)); let bit := fun (v : Bool) => if v then (1 : ZMod 4) else 0; ∃ i j : Fin 6, i < j ∧ ∀ flag : Bool, let S := R.filter (fun p => (p i == p j) == flag); ∀ x : Fin 6 → Bool, x ∈ S ↔ ∃ c : (Fin 6 → Bool) → ZMod 4, (∑ p ∈ S, c p) = 1 ∧ ∀ k : Fin 6, (∑ p ∈ S, c p * bit (p k)) = bit (x k) := by
  intro R bit
  refine ⟨0, 3, by decide, ?_⟩
  intro flag S x
  constructor
  · intro hx
    refine ⟨fun p => if p = x then 1 else 0, ?_, ?_⟩
    · simp [hx]
    · intro k
      simp [ite_mul, hx]
  · rintro ⟨c, h1, h2⟩
    cases flag
    · have e1 := key S 1 ![3, 1, 1, 1, 3, 1] (by decide) x c h1 h2
      have e2 := key S 0 ![0, 1, 1, 0, 3, 3] (by decide) x c h1 h2
      clear h1 h2 c
      revert x
      decide
    · have e1 := key S 2 ![1, 3, 3, 1, 3, 1] (by decide) x c h1 h2
      have e2 := key S 0 ![0, 1, 1, 0, 3, 3] (by decide) x c h1 h2
      clear h1 h2 c
      revert x
      decide

import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4382

theorem memc {α : Type} [Fintype α] (P : α → Prop) (a : α) :
    a ∈ @Finset.filter α P (fun x => Classical.propDecidable (P x)) Finset.univ ↔ P a := by
  simp

theorem combo {n k t : Nat} (R : Finset (Fin n → Bool)) (bit : Bool → ZMod k)
    (q : Fin t → Fin n → Bool) (w : Fin t → ZMod k) (x : Fin n → Bool)
    (hq : ∀ j, q j ∈ R) (h1 : ∑ j, w j = 1) (h2 : ∀ i, ∑ j, w j * bit (q j i) = bit (x i)) :
    ∃ c : (Fin n → Bool) → ZMod k,
      (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit (p i)) = bit (x i) := by
  refine ⟨fun p => ∑ j, if p = q j then w j else 0, ?_, fun i => ?_⟩
  · rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', hq, ite_true]
    exact h1
  · simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', hq, ite_true]
    exact h2 i

theorem kill {k n : Nat} (R : Finset (Fin n → Bool)) (bit : Bool → ZMod k) (x : Fin n → Bool)
    (c : (Fin n → Bool) → ZMod k)
    (h1 : (∑ p ∈ R, c p) = 1) (h2 : ∀ i, (∑ p ∈ R, c p * bit (p i)) = bit (x i))
    (a0 : ZMod k) (a : Fin n → ZMod k) (hR : ∀ p ∈ R, a0 + ∑ i, a i * bit (p i) = 0) :
    a0 + ∑ i, a i * bit (x i) = 0 := by
  have e : a0 + ∑ i, a i * bit (x i) = ∑ p ∈ R, c p * (a0 + ∑ i, a i * bit (p i)) := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [← Finset.sum_mul, h1, one_mul, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← h2 i, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun p _ => by ring)
  rw [e]
  exact Finset.sum_eq_zero (fun p hp => by rw [hR p hp, mul_zero])

theorem pt3 (x : Fin 5 → Bool) :
    x ∈ Finset.univ.filter (fun p : Fin 5 → Bool => (Finset.univ.filter (fun i => p i = true)).card ∈ ({1, 4} : Finset Nat)) ↔ (2 : ZMod 3) + ∑ i : Fin 5, (1 : ZMod 3) * (if x i = true then (1 : ZMod 3) else 0) = 0 := by
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  have key : ∀ b0 b1 b2 b3 b4 : Bool,
      (Finset.univ.filter (fun i => ![b0, b1, b2, b3, b4] i = true)).card ∈ ({1, 4} : Finset Nat) ↔ (2 : ZMod 3) + ∑ i : Fin 5, (1 : ZMod 3) * (if ![b0, b1, b2, b3, b4] i = true then (1 : ZMod 3) else 0) = 0 := by
    decide +kernel
  have hx : x = ![x 0, x 1, x 2, x 3, x 4] := by
    funext i
    fin_cases i <;> rfl
  rw [hx]
  exact key _ _ _ _ _

theorem hq (j : Fin 6) : (![![true, false, false, false, false], ![false, true, false, false, false], ![false, false, true, false, false], ![false, false, false, true, false], ![false, false, false, false, true], ![false, true, true, true, true]] : Fin 6 → Fin 5 → Bool) j ∈ Finset.univ.filter (fun p : Fin 5 → Bool => (Finset.univ.filter (fun i => p i = true)).card ∈ ({1, 4} : Finset Nat)) := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  revert j
  decide +kernel

theorem pt2 (x : Fin 5 → Bool) :
    (∑ j, (![(if x 0 = true then (1 : ZMod 2) else 0), (if x 1 = true then (1 : ZMod 2) else 0) - (1 - ((if x 0 = true then (1 : ZMod 2) else 0) + (if x 1 = true then (1 : ZMod 2) else 0) + (if x 2 = true then (1 : ZMod 2) else 0) + (if x 3 = true then (1 : ZMod 2) else 0) + (if x 4 = true then (1 : ZMod 2) else 0))), (if x 2 = true then (1 : ZMod 2) else 0) - (1 - ((if x 0 = true then (1 : ZMod 2) else 0) + (if x 1 = true then (1 : ZMod 2) else 0) + (if x 2 = true then (1 : ZMod 2) else 0) + (if x 3 = true then (1 : ZMod 2) else 0) + (if x 4 = true then (1 : ZMod 2) else 0))), (if x 3 = true then (1 : ZMod 2) else 0) - (1 - ((if x 0 = true then (1 : ZMod 2) else 0) + (if x 1 = true then (1 : ZMod 2) else 0) + (if x 2 = true then (1 : ZMod 2) else 0) + (if x 3 = true then (1 : ZMod 2) else 0) + (if x 4 = true then (1 : ZMod 2) else 0))), (if x 4 = true then (1 : ZMod 2) else 0) - (1 - ((if x 0 = true then (1 : ZMod 2) else 0) + (if x 1 = true then (1 : ZMod 2) else 0) + (if x 2 = true then (1 : ZMod 2) else 0) + (if x 3 = true then (1 : ZMod 2) else 0) + (if x 4 = true then (1 : ZMod 2) else 0))), (1 - ((if x 0 = true then (1 : ZMod 2) else 0) + (if x 1 = true then (1 : ZMod 2) else 0) + (if x 2 = true then (1 : ZMod 2) else 0) + (if x 3 = true then (1 : ZMod 2) else 0) + (if x 4 = true then (1 : ZMod 2) else 0)))] : Fin 6 → ZMod 2) j = 1) ∧ ∀ i, (∑ j, (![(if x 0 = true then (1 : ZMod 2) else 0), (if x 1 = true then (1 : ZMod 2) else 0) - (1 - ((if x 0 = true then (1 : ZMod 2) else 0) + (if x 1 = true then (1 : ZMod 2) else 0) + (if x 2 = true then (1 : ZMod 2) else 0) + (if x 3 = true then (1 : ZMod 2) else 0) + (if x 4 = true then (1 : ZMod 2) else 0))), (if x 2 = true then (1 : ZMod 2) else 0) - (1 - ((if x 0 = true then (1 : ZMod 2) else 0) + (if x 1 = true then (1 : ZMod 2) else 0) + (if x 2 = true then (1 : ZMod 2) else 0) + (if x 3 = true then (1 : ZMod 2) else 0) + (if x 4 = true then (1 : ZMod 2) else 0))), (if x 3 = true then (1 : ZMod 2) else 0) - (1 - ((if x 0 = true then (1 : ZMod 2) else 0) + (if x 1 = true then (1 : ZMod 2) else 0) + (if x 2 = true then (1 : ZMod 2) else 0) + (if x 3 = true then (1 : ZMod 2) else 0) + (if x 4 = true then (1 : ZMod 2) else 0))), (if x 4 = true then (1 : ZMod 2) else 0) - (1 - ((if x 0 = true then (1 : ZMod 2) else 0) + (if x 1 = true then (1 : ZMod 2) else 0) + (if x 2 = true then (1 : ZMod 2) else 0) + (if x 3 = true then (1 : ZMod 2) else 0) + (if x 4 = true then (1 : ZMod 2) else 0))), (1 - ((if x 0 = true then (1 : ZMod 2) else 0) + (if x 1 = true then (1 : ZMod 2) else 0) + (if x 2 = true then (1 : ZMod 2) else 0) + (if x 3 = true then (1 : ZMod 2) else 0) + (if x 4 = true then (1 : ZMod 2) else 0)))] : Fin 6 → ZMod 2) j * (if (![![true, false, false, false, false], ![false, true, false, false, false], ![false, false, true, false, false], ![false, false, false, true, false], ![false, false, false, false, true], ![false, true, true, true, true]] : Fin 6 → Fin 5 → Bool) j i = true then (1 : ZMod 2) else 0)) = (if x i = true then (1 : ZMod 2) else 0) := by
  have key : ∀ b0 b1 b2 b3 b4 : Bool,
      (∑ j, (![(if ![b0, b1, b2, b3, b4] 0 = true then (1 : ZMod 2) else 0), (if ![b0, b1, b2, b3, b4] 1 = true then (1 : ZMod 2) else 0) - (1 - ((if ![b0, b1, b2, b3, b4] 0 = true then (1 : ZMod 2) else 0) + (if ![b0, b1, b2, b3, b4] 1 = true then (1 : ZMod 2) else 0) + (if ![b0, b1, b2, b3, b4] 2 = true then (1 : ZMod 2) else 0) + (if ![b0, b1, b2, b3, b4] 3 = true then (1 : ZMod 2) else 0) + (if ![b0, b1, b2, b3, b4] 4 = true then (1 : ZMod 2) else 0))), (if ![b0, b1, b2, b3, b4] 2 = true then (1 : ZMod 2) else 0) - (1 - ((if ![b0, b1, b2, b3, b4] 0 = true then (1 : ZMod 2) else 0) + (if ![b0, b1, b2, b3, b4] 1 = true then (1 : ZMod 2) else 0) + (if ![b0, b1, b2, b3, b4] 2 = true then (1 : ZMod 2) else 0) + (if ![b0, b1, b2, b3, b4] 3 = true then (1 : ZMod 2) else 0) + (if ![b0, b1, b2, b3, b4] 4 = true then (1 : ZMod 2) else 0))), (if ![b0, b1, b2, b3, b4] 3 = true then (1 : ZMod 2) else 0) - (1 - ((if ![b0, b1, b2, b3, b4] 0 = true then (1 : ZMod 2) else 0) + (if ![b0, b1, b2, b3, b4] 1 = true then (1 : ZMod 2) else 0) + (if ![b0, b1, b2, b3, b4] 2 = true then (1 : ZMod 2) else 0) + (if ![b0, b1, b2, b3, b4] 3 = true then (1 : ZMod 2) else 0) + (if ![b0, b1, b2, b3, b4] 4 = true then (1 : ZMod 2) else 0))), (if ![b0, b1, b2, b3, b4] 4 = true then (1 : ZMod 2) else 0) - (1 - ((if ![b0, b1, b2, b3, b4] 0 = true then (1 : ZMod 2) else 0) + (if ![b0, b1, b2, b3, b4] 1 = true then (1 : ZMod 2) else 0) + (if ![b0, b1, b2, b3, b4] 2 = true then (1 : ZMod 2) else 0) + (if ![b0, b1, b2, b3, b4] 3 = true then (1 : ZMod 2) else 0) + (if ![b0, b1, b2, b3, b4] 4 = true then (1 : ZMod 2) else 0))), (1 - ((if ![b0, b1, b2, b3, b4] 0 = true then (1 : ZMod 2) else 0) + (if ![b0, b1, b2, b3, b4] 1 = true then (1 : ZMod 2) else 0) + (if ![b0, b1, b2, b3, b4] 2 = true then (1 : ZMod 2) else 0) + (if ![b0, b1, b2, b3, b4] 3 = true then (1 : ZMod 2) else 0) + (if ![b0, b1, b2, b3, b4] 4 = true then (1 : ZMod 2) else 0)))] : Fin 6 → ZMod 2) j = 1) ∧ ∀ i, (∑ j, (![(if ![b0, b1, b2, b3, b4] 0 = true then (1 : ZMod 2) else 0), (if ![b0, b1, b2, b3, b4] 1 = true then (1 : ZMod 2) else 0) - (1 - ((if ![b0, b1, b2, b3, b4] 0 = true then (1 : ZMod 2) else 0) + (if ![b0, b1, b2, b3, b4] 1 = true then (1 : ZMod 2) else 0) + (if ![b0, b1, b2, b3, b4] 2 = true then (1 : ZMod 2) else 0) + (if ![b0, b1, b2, b3, b4] 3 = true then (1 : ZMod 2) else 0) + (if ![b0, b1, b2, b3, b4] 4 = true then (1 : ZMod 2) else 0))), (if ![b0, b1, b2, b3, b4] 2 = true then (1 : ZMod 2) else 0) - (1 - ((if ![b0, b1, b2, b3, b4] 0 = true then (1 : ZMod 2) else 0) + (if ![b0, b1, b2, b3, b4] 1 = true then (1 : ZMod 2) else 0) + (if ![b0, b1, b2, b3, b4] 2 = true then (1 : ZMod 2) else 0) + (if ![b0, b1, b2, b3, b4] 3 = true then (1 : ZMod 2) else 0) + (if ![b0, b1, b2, b3, b4] 4 = true then (1 : ZMod 2) else 0))), (if ![b0, b1, b2, b3, b4] 3 = true then (1 : ZMod 2) else 0) - (1 - ((if ![b0, b1, b2, b3, b4] 0 = true then (1 : ZMod 2) else 0) + (if ![b0, b1, b2, b3, b4] 1 = true then (1 : ZMod 2) else 0) + (if ![b0, b1, b2, b3, b4] 2 = true then (1 : ZMod 2) else 0) + (if ![b0, b1, b2, b3, b4] 3 = true then (1 : ZMod 2) else 0) + (if ![b0, b1, b2, b3, b4] 4 = true then (1 : ZMod 2) else 0))), (if ![b0, b1, b2, b3, b4] 4 = true then (1 : ZMod 2) else 0) - (1 - ((if ![b0, b1, b2, b3, b4] 0 = true then (1 : ZMod 2) else 0) + (if ![b0, b1, b2, b3, b4] 1 = true then (1 : ZMod 2) else 0) + (if ![b0, b1, b2, b3, b4] 2 = true then (1 : ZMod 2) else 0) + (if ![b0, b1, b2, b3, b4] 3 = true then (1 : ZMod 2) else 0) + (if ![b0, b1, b2, b3, b4] 4 = true then (1 : ZMod 2) else 0))), (1 - ((if ![b0, b1, b2, b3, b4] 0 = true then (1 : ZMod 2) else 0) + (if ![b0, b1, b2, b3, b4] 1 = true then (1 : ZMod 2) else 0) + (if ![b0, b1, b2, b3, b4] 2 = true then (1 : ZMod 2) else 0) + (if ![b0, b1, b2, b3, b4] 3 = true then (1 : ZMod 2) else 0) + (if ![b0, b1, b2, b3, b4] 4 = true then (1 : ZMod 2) else 0)))] : Fin 6 → ZMod 2) j * (if (![![true, false, false, false, false], ![false, true, false, false, false], ![false, false, true, false, false], ![false, false, false, true, false], ![false, false, false, false, true], ![false, true, true, true, true]] : Fin 6 → Fin 5 → Bool) j i = true then (1 : ZMod 2) else 0)) = (if ![b0, b1, b2, b3, b4] i = true then (1 : ZMod 2) else 0) := by
    decide +kernel
  have hx : x = ![x 0, x 1, x 2, x 3, x 4] := by
    funext i
    fin_cases i <;> rfl
  rw [hx]
  exact key _ _ _ _ _

theorem pt4 (x : Fin 5 → Bool) :
    (∑ j, (![(if x 0 = true then (1 : ZMod 4) else 0), (if x 1 = true then (1 : ZMod 4) else 0) - (1 - ((if x 0 = true then (1 : ZMod 4) else 0) + (if x 1 = true then (1 : ZMod 4) else 0) + (if x 2 = true then (1 : ZMod 4) else 0) + (if x 3 = true then (1 : ZMod 4) else 0) + (if x 4 = true then (1 : ZMod 4) else 0))), (if x 2 = true then (1 : ZMod 4) else 0) - (1 - ((if x 0 = true then (1 : ZMod 4) else 0) + (if x 1 = true then (1 : ZMod 4) else 0) + (if x 2 = true then (1 : ZMod 4) else 0) + (if x 3 = true then (1 : ZMod 4) else 0) + (if x 4 = true then (1 : ZMod 4) else 0))), (if x 3 = true then (1 : ZMod 4) else 0) - (1 - ((if x 0 = true then (1 : ZMod 4) else 0) + (if x 1 = true then (1 : ZMod 4) else 0) + (if x 2 = true then (1 : ZMod 4) else 0) + (if x 3 = true then (1 : ZMod 4) else 0) + (if x 4 = true then (1 : ZMod 4) else 0))), (if x 4 = true then (1 : ZMod 4) else 0) - (1 - ((if x 0 = true then (1 : ZMod 4) else 0) + (if x 1 = true then (1 : ZMod 4) else 0) + (if x 2 = true then (1 : ZMod 4) else 0) + (if x 3 = true then (1 : ZMod 4) else 0) + (if x 4 = true then (1 : ZMod 4) else 0))), (1 - ((if x 0 = true then (1 : ZMod 4) else 0) + (if x 1 = true then (1 : ZMod 4) else 0) + (if x 2 = true then (1 : ZMod 4) else 0) + (if x 3 = true then (1 : ZMod 4) else 0) + (if x 4 = true then (1 : ZMod 4) else 0)))] : Fin 6 → ZMod 4) j = 1) ∧ ∀ i, (∑ j, (![(if x 0 = true then (1 : ZMod 4) else 0), (if x 1 = true then (1 : ZMod 4) else 0) - (1 - ((if x 0 = true then (1 : ZMod 4) else 0) + (if x 1 = true then (1 : ZMod 4) else 0) + (if x 2 = true then (1 : ZMod 4) else 0) + (if x 3 = true then (1 : ZMod 4) else 0) + (if x 4 = true then (1 : ZMod 4) else 0))), (if x 2 = true then (1 : ZMod 4) else 0) - (1 - ((if x 0 = true then (1 : ZMod 4) else 0) + (if x 1 = true then (1 : ZMod 4) else 0) + (if x 2 = true then (1 : ZMod 4) else 0) + (if x 3 = true then (1 : ZMod 4) else 0) + (if x 4 = true then (1 : ZMod 4) else 0))), (if x 3 = true then (1 : ZMod 4) else 0) - (1 - ((if x 0 = true then (1 : ZMod 4) else 0) + (if x 1 = true then (1 : ZMod 4) else 0) + (if x 2 = true then (1 : ZMod 4) else 0) + (if x 3 = true then (1 : ZMod 4) else 0) + (if x 4 = true then (1 : ZMod 4) else 0))), (if x 4 = true then (1 : ZMod 4) else 0) - (1 - ((if x 0 = true then (1 : ZMod 4) else 0) + (if x 1 = true then (1 : ZMod 4) else 0) + (if x 2 = true then (1 : ZMod 4) else 0) + (if x 3 = true then (1 : ZMod 4) else 0) + (if x 4 = true then (1 : ZMod 4) else 0))), (1 - ((if x 0 = true then (1 : ZMod 4) else 0) + (if x 1 = true then (1 : ZMod 4) else 0) + (if x 2 = true then (1 : ZMod 4) else 0) + (if x 3 = true then (1 : ZMod 4) else 0) + (if x 4 = true then (1 : ZMod 4) else 0)))] : Fin 6 → ZMod 4) j * (if (![![true, false, false, false, false], ![false, true, false, false, false], ![false, false, true, false, false], ![false, false, false, true, false], ![false, false, false, false, true], ![false, true, true, true, true]] : Fin 6 → Fin 5 → Bool) j i = true then (1 : ZMod 4) else 0)) = (if x i = true then (1 : ZMod 4) else 0) := by
  have key : ∀ b0 b1 b2 b3 b4 : Bool,
      (∑ j, (![(if ![b0, b1, b2, b3, b4] 0 = true then (1 : ZMod 4) else 0), (if ![b0, b1, b2, b3, b4] 1 = true then (1 : ZMod 4) else 0) - (1 - ((if ![b0, b1, b2, b3, b4] 0 = true then (1 : ZMod 4) else 0) + (if ![b0, b1, b2, b3, b4] 1 = true then (1 : ZMod 4) else 0) + (if ![b0, b1, b2, b3, b4] 2 = true then (1 : ZMod 4) else 0) + (if ![b0, b1, b2, b3, b4] 3 = true then (1 : ZMod 4) else 0) + (if ![b0, b1, b2, b3, b4] 4 = true then (1 : ZMod 4) else 0))), (if ![b0, b1, b2, b3, b4] 2 = true then (1 : ZMod 4) else 0) - (1 - ((if ![b0, b1, b2, b3, b4] 0 = true then (1 : ZMod 4) else 0) + (if ![b0, b1, b2, b3, b4] 1 = true then (1 : ZMod 4) else 0) + (if ![b0, b1, b2, b3, b4] 2 = true then (1 : ZMod 4) else 0) + (if ![b0, b1, b2, b3, b4] 3 = true then (1 : ZMod 4) else 0) + (if ![b0, b1, b2, b3, b4] 4 = true then (1 : ZMod 4) else 0))), (if ![b0, b1, b2, b3, b4] 3 = true then (1 : ZMod 4) else 0) - (1 - ((if ![b0, b1, b2, b3, b4] 0 = true then (1 : ZMod 4) else 0) + (if ![b0, b1, b2, b3, b4] 1 = true then (1 : ZMod 4) else 0) + (if ![b0, b1, b2, b3, b4] 2 = true then (1 : ZMod 4) else 0) + (if ![b0, b1, b2, b3, b4] 3 = true then (1 : ZMod 4) else 0) + (if ![b0, b1, b2, b3, b4] 4 = true then (1 : ZMod 4) else 0))), (if ![b0, b1, b2, b3, b4] 4 = true then (1 : ZMod 4) else 0) - (1 - ((if ![b0, b1, b2, b3, b4] 0 = true then (1 : ZMod 4) else 0) + (if ![b0, b1, b2, b3, b4] 1 = true then (1 : ZMod 4) else 0) + (if ![b0, b1, b2, b3, b4] 2 = true then (1 : ZMod 4) else 0) + (if ![b0, b1, b2, b3, b4] 3 = true then (1 : ZMod 4) else 0) + (if ![b0, b1, b2, b3, b4] 4 = true then (1 : ZMod 4) else 0))), (1 - ((if ![b0, b1, b2, b3, b4] 0 = true then (1 : ZMod 4) else 0) + (if ![b0, b1, b2, b3, b4] 1 = true then (1 : ZMod 4) else 0) + (if ![b0, b1, b2, b3, b4] 2 = true then (1 : ZMod 4) else 0) + (if ![b0, b1, b2, b3, b4] 3 = true then (1 : ZMod 4) else 0) + (if ![b0, b1, b2, b3, b4] 4 = true then (1 : ZMod 4) else 0)))] : Fin 6 → ZMod 4) j = 1) ∧ ∀ i, (∑ j, (![(if ![b0, b1, b2, b3, b4] 0 = true then (1 : ZMod 4) else 0), (if ![b0, b1, b2, b3, b4] 1 = true then (1 : ZMod 4) else 0) - (1 - ((if ![b0, b1, b2, b3, b4] 0 = true then (1 : ZMod 4) else 0) + (if ![b0, b1, b2, b3, b4] 1 = true then (1 : ZMod 4) else 0) + (if ![b0, b1, b2, b3, b4] 2 = true then (1 : ZMod 4) else 0) + (if ![b0, b1, b2, b3, b4] 3 = true then (1 : ZMod 4) else 0) + (if ![b0, b1, b2, b3, b4] 4 = true then (1 : ZMod 4) else 0))), (if ![b0, b1, b2, b3, b4] 2 = true then (1 : ZMod 4) else 0) - (1 - ((if ![b0, b1, b2, b3, b4] 0 = true then (1 : ZMod 4) else 0) + (if ![b0, b1, b2, b3, b4] 1 = true then (1 : ZMod 4) else 0) + (if ![b0, b1, b2, b3, b4] 2 = true then (1 : ZMod 4) else 0) + (if ![b0, b1, b2, b3, b4] 3 = true then (1 : ZMod 4) else 0) + (if ![b0, b1, b2, b3, b4] 4 = true then (1 : ZMod 4) else 0))), (if ![b0, b1, b2, b3, b4] 3 = true then (1 : ZMod 4) else 0) - (1 - ((if ![b0, b1, b2, b3, b4] 0 = true then (1 : ZMod 4) else 0) + (if ![b0, b1, b2, b3, b4] 1 = true then (1 : ZMod 4) else 0) + (if ![b0, b1, b2, b3, b4] 2 = true then (1 : ZMod 4) else 0) + (if ![b0, b1, b2, b3, b4] 3 = true then (1 : ZMod 4) else 0) + (if ![b0, b1, b2, b3, b4] 4 = true then (1 : ZMod 4) else 0))), (if ![b0, b1, b2, b3, b4] 4 = true then (1 : ZMod 4) else 0) - (1 - ((if ![b0, b1, b2, b3, b4] 0 = true then (1 : ZMod 4) else 0) + (if ![b0, b1, b2, b3, b4] 1 = true then (1 : ZMod 4) else 0) + (if ![b0, b1, b2, b3, b4] 2 = true then (1 : ZMod 4) else 0) + (if ![b0, b1, b2, b3, b4] 3 = true then (1 : ZMod 4) else 0) + (if ![b0, b1, b2, b3, b4] 4 = true then (1 : ZMod 4) else 0))), (1 - ((if ![b0, b1, b2, b3, b4] 0 = true then (1 : ZMod 4) else 0) + (if ![b0, b1, b2, b3, b4] 1 = true then (1 : ZMod 4) else 0) + (if ![b0, b1, b2, b3, b4] 2 = true then (1 : ZMod 4) else 0) + (if ![b0, b1, b2, b3, b4] 3 = true then (1 : ZMod 4) else 0) + (if ![b0, b1, b2, b3, b4] 4 = true then (1 : ZMod 4) else 0)))] : Fin 6 → ZMod 4) j * (if (![![true, false, false, false, false], ![false, true, false, false, false], ![false, false, true, false, false], ![false, false, false, true, false], ![false, false, false, false, true], ![false, true, true, true, true]] : Fin 6 → Fin 5 → Bool) j i = true then (1 : ZMod 4) else 0)) = (if ![b0, b1, b2, b3, b4] i = true then (1 : ZMod 4) else 0) := by
    decide +kernel
  have hx : x = ![x 0, x 1, x 2, x 3, x 4] := by
    funext i
    fin_cases i <;> rfl
  rw [hx]
  exact key _ _ _ _ _

end PEqualNP.Outside.L_lib_4382

open PEqualNP.Outside.L_lib_4382 in
theorem PEqualNP.Outside.L_lib_4382 :
    let weightRel : Finset Nat → Finset (Fin 5 → Bool) := fun W => Finset.univ.filter (fun p => (Finset.univ.filter (fun i => p i = true)).card ∈ W)
    let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
    let InHull : (k : Nat) → Finset (Fin 5 → Bool) → (Fin 5 → Bool) → Prop := fun k R x =>
      ∃ c : (Fin 5 → Bool) → ZMod k,
        (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
    let hull : (k : Nat) → Finset (Fin 5 → Bool) → Finset (Fin 5 → Bool) := fun k R =>
      @Finset.filter (Fin 5 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
        Finset.univ
    (weightRel {1, 4}).card = 10 ∧
      hull 3 (weightRel {1, 4}) = weightRel {1, 4} ∧
      hull 2 (weightRel {1, 4}) = Finset.univ ∧
      hull 4 (weightRel {1, 4}) = Finset.univ := by
  intro weightRel bit InHull hull
  refine ⟨by decide +kernel, ?_, ?_, ?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨c, h1, h2⟩ := (memc _ _).mp hx
      exact (pt3 x).mpr (kill (weightRel {1, 4}) (bit 3) x c h1 h2 2 (fun _ => 1) (fun p hp => (pt3 p).mp hp))
    · intro hm
      refine (memc _ _).mpr (combo (weightRel {1, 4}) (bit 3) ![x] ![1] x ?_ ?_ ?_)
      · intro j
        fin_cases j
        exact hm
      · simp
      · intro i
        simp
  · ext x
    simp only [Finset.mem_univ, iff_true]
    exact (memc _ _).mpr (combo (weightRel {1, 4}) (bit 2) _ _ x hq (pt2 x).1 (pt2 x).2)
  · ext x
    simp only [Finset.mem_univ, iff_true]
    exact (memc _ _).mpr (combo (weightRel {1, 4}) (bit 4) _ _ x hq (pt4 x).1 (pt4 x).2)

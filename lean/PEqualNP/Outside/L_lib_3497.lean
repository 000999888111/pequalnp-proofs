import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3497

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
    simp only [Finset.sum_ite_eq', hq, if_true]
    exact h1
  · simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', hq, if_true]
    exact h2 i

end PEqualNP.Outside.L_lib_3497

open PEqualNP.Outside.L_lib_3497 in
theorem PEqualNP.Outside.L_lib_3497 :
    ∀ m : Nat,
      let swap : (Fin 3 → Bool) → (Fin 3 → Bool) := fun p i => !p i
      let SwapClosed : Finset (Fin 3 → Bool) → Prop := fun R => ∀ p ∈ R, swap p ∈ R
      let nae : Finset (Fin 3 → Bool) := Finset.univ.filter (fun p => ∃ i j, p i ≠ p j)
      let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
      let InHull : (k : Nat) → Finset (Fin 3 → Bool) → (Fin 3 → Bool) → Prop := fun k R x =>
        ∃ c : (Fin 3 → Bool) → ZMod k,
          (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
      let hull : (k : Nat) → Finset (Fin 3 → Bool) → Finset (Fin 3 → Bool) := fun k R =>
        @Finset.filter (Fin 3 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
          Finset.univ
      nae.card = 6 ∧ SwapClosed nae ∧ hull m nae = Finset.univ ∧ hull m nae ≠ nae := by
  intro m swap SwapClosed nae bit InHull hull
  have hU : hull m nae = Finset.univ := by
    ext x
    simp only [Finset.mem_univ, iff_true]
    by_cases hm : x ∈ nae
    · refine (memc _ _).mpr (combo nae (bit m) ![x] ![1] x ?_ ?_ ?_)
      · intro j
        fin_cases j
        exact hm
      · simp
      · intro i
        simp
    · have hx : x = ![false, false, false] ∨ x = ![true, true, true] := by
        revert hm x
        decide
      rcases hx with rfl | rfl
      · refine (memc _ _).mpr (combo nae (bit m) ![![true, false, false], ![false, true, false], ![true, true, false]] ![1, 1, -1] _ ?_ ?_ ?_)
        · intro j
          fin_cases j <;> decide
        · simp [Fin.sum_univ_three]
        · intro i
          fin_cases i <;> simp [Fin.sum_univ_three, bit]
      · refine (memc _ _).mpr (combo nae (bit m) ![![true, true, false], ![true, false, true], ![true, false, false]] ![1, 1, -1] _ ?_ ?_ ?_)
        · intro j
          fin_cases j <;> decide
        · simp [Fin.sum_univ_three]
        · intro i
          fin_cases i <;> simp [Fin.sum_univ_three, bit]
  refine ⟨by decide, by decide, hU, ?_⟩
  intro h
  have h5 : (![false, false, false] : Fin 3 → Bool) ∈ nae := by
    rw [← h, hU]
    exact Finset.mem_univ _
  revert h5
  decide

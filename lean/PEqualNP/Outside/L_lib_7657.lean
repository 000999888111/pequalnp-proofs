import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import PEqualNP.Defs

set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_7657 :
    let fits := fun (keep : Bool) (a b : Fin 3) => ∃ x2 x3 x4 : Fin 3, (3 : Nat).testBit b.val = true ∧ (6 : Nat).testBit x2.val = true ∧ (3 : Nat).testBit x3.val = true ∧ (3 : Nat).testBit x4.val = true ∧ a ≠ x3 ∧ a ≠ x4 ∧ b ≠ x2 ∧ x2 ≠ x3 ∧ (keep = false ∨ x3 ≠ x4); ∀ a b : Fin 3, (fits true a b ↔ (192 : Nat).testBit (3 * a.val + b.val) = true) ∧ ((fits false a b ∧ ¬ fits true a b) ↔ (27 : Nat).testBit (3 * a.val + b.val) = true) := by
  intro fits a b
  fin_cases a <;> fin_cases b <;> refine ⟨?_, ?_⟩ <;> simp only [fits] <;> decide

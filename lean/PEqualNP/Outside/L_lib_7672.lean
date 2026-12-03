import Mathlib

theorem PEqualNP.Outside.L_lib_7672 :
    let fits := fun (keep : Bool) (a b : Fin 3) => ∃ x2 x3 : Fin 3, (5 : Nat).testBit b.val = true ∧ (6 : Nat).testBit x3.val = true ∧ a ≠ x2 ∧ a ≠ x3 ∧ b ≠ x2 ∧ (keep = false ∨ b ≠ x3); ∀ a b : Fin 3, (fits true a b ↔ (333 : Nat).testBit (3 * a.val + b.val) = true) ∧ ((fits false a b ∧ ¬ fits true a b) ↔ (32 : Nat).testBit (3 * a.val + b.val) = true) := by
  dsimp only
  intro a b
  fin_cases a <;> fin_cases b <;> decide

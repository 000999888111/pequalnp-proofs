import Mathlib

theorem PEqualNP.Outside.L_lib_7643 :
    let fits := fun (a b : Fin 3) => ∃ x2 x3 x4 x5 x6 : Fin 3, (3 : Nat).testBit x2.val = true ∧ (3 : Nat).testBit x3.val = true ∧ (5 : Nat).testBit x5.val = true ∧ a ≠ x2 ∧ a ≠ x4 ∧ b ≠ x3 ∧ x2 ≠ x3 ∧ x2 ≠ x5 ∧ x2 ≠ x6 ∧ x3 ≠ x5 ∧ x4 ≠ x6; ∀ a b : Fin 3, fits a b ↔ (494 : Nat).testBit (3 * a.val + b.val) = true := by
  dsimp only
  intro a b
  fin_cases a <;> fin_cases b <;> decide

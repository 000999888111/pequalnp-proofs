import Mathlib

theorem PEqualNP.Outside.L_lib_7609 :
    let fits := fun (a b : Fin 3) => ∃ x2 x3 x4 x5 x6 : Fin 3, (3 : Nat).testBit b.val = true ∧ (3 : Nat).testBit x2.val = true ∧ (6 : Nat).testBit x3.val = true ∧ (3 : Nat).testBit x5.val = true ∧ (6 : Nat).testBit x6.val = true ∧ a ≠ b ∧ a ≠ x5 ∧ a ≠ x6 ∧ b ≠ x3 ∧ b ≠ x4 ∧ b ≠ x5 ∧ x2 ≠ x3 ∧ x2 ≠ x4 ∧ x2 ≠ x6; ∀ a b : Fin 3, fits a b ↔ (192 : Nat).testBit (3 * a.val + b.val) = true := by
  dsimp only
  intro a b
  fin_cases a <;> fin_cases b <;> decide

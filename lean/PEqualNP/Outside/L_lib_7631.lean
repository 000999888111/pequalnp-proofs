import Mathlib

theorem PEqualNP.Outside.L_lib_7631 :
    let fits := fun (a b : Fin 3) => ∃ x2 x3 x4 x5 x6 : Fin 3, (6 : Nat).testBit a.val = true ∧ (6 : Nat).testBit b.val = true ∧ (6 : Nat).testBit x2.val = true ∧ (3 : Nat).testBit x3.val = true ∧ (5 : Nat).testBit x4.val = true ∧ (6 : Nat).testBit x5.val = true ∧ (5 : Nat).testBit x6.val = true ∧ a ≠ x2 ∧ b ≠ x2 ∧ b ≠ x6 ∧ x2 ≠ x5 ∧ x3 ≠ x4 ∧ x3 ≠ x6 ∧ x4 ≠ x5; ∀ a b : Fin 3, fits a b ↔ (272 : Nat).testBit (3 * a.val + b.val) = true := by
  dsimp only
  intro a b
  fin_cases a <;> fin_cases b <;> decide

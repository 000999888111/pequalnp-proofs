import Mathlib

theorem PEqualNP.Outside.L_lib_7647 :
    let fits := fun (a b : Fin 3) => ∃ x2 x3 x4 x5 x6 : Fin 3, (5 : Nat).testBit x3.val = true ∧ (3 : Nat).testBit x5.val = true ∧ (6 : Nat).testBit x6.val = true ∧ a ≠ x2 ∧ a ≠ x4 ∧ b ≠ x3 ∧ x2 ≠ x3 ∧ x2 ≠ x4 ∧ x2 ≠ x5 ∧ x3 ≠ x5 ∧ x3 ≠ x6 ∧ x5 ≠ x6; ∀ a b : Fin 3, fits a b ↔ (247 : Nat).testBit (3 * a.val + b.val) = true := by
  dsimp only
  intro a b
  fin_cases a <;> fin_cases b <;> decide

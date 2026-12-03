import Mathlib

theorem PEqualNP.Outside.L_lib_7625 :
    let fits := fun (a b : Fin 3) => ∃ x2 x3 : Fin 3, (6 : Nat).testBit x2.val = true ∧ (3 : Nat).testBit x3.val = true ∧ a ≠ x2 ∧ b ≠ x2 ∧ b ≠ x3 ∧ x2 ≠ x3; ∀ a b : Fin 3, fits a b ↔ (287 : Nat).testBit (3 * a.val + b.val) = true := by
  decide

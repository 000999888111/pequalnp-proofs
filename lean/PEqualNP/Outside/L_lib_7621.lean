import Mathlib

theorem PEqualNP.Outside.L_lib_7621 :
    let fits := fun (a b : Fin 3) => ∃ x2 x3 x4 x5 : Fin 3, (6 : Nat).testBit a.val = true ∧ (5 : Nat).testBit b.val = true ∧ (3 : Nat).testBit x2.val = true ∧ (5 : Nat).testBit x3.val = true ∧ (6 : Nat).testBit x4.val = true ∧ (5 : Nat).testBit x5.val = true ∧ a ≠ b ∧ a ≠ x2 ∧ a ≠ x3 ∧ b ≠ x2 ∧ x2 ≠ x4 ∧ x2 ≠ x5 ∧ x3 ≠ x4 ∧ x4 ≠ x5; ∀ a b : Fin 3, fits a b ↔ (96 : Nat).testBit (3 * a.val + b.val) = true := by
  decide

import Mathlib

theorem PEqualNP.Outside.L_lib_7651 :
  let fits := fun (a b : Fin 3) => ∃ x2 x3 x4 x5 x6 : Fin 3, (6 : Nat).testBit x3.val = true ∧ (3 : Nat).testBit x4.val = true ∧ (3 : Nat).testBit x5.val = true ∧ (5 : Nat).testBit x6.val = true ∧ a ≠ x2 ∧ a ≠ x3 ∧ a ≠ x4 ∧ a ≠ x6 ∧ b ≠ x2 ∧ b ≠ x3 ∧ b ≠ x4 ∧ x2 ≠ x5 ∧ x5 ≠ x6; ∀ a b : Fin 3, fits a b ↔ (277 : Nat).testBit (3 * a.val + b.val) = true := by
  dsimp only
  decide

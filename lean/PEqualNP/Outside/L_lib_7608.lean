import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7608 : (let fits := fun (a b : Fin 3) => ∃ x2 x3 x4 x5 : Fin 3, (6 : Nat).testBit a.val = true ∧ (6 : Nat).testBit x2.val = true ∧ (5 : Nat).testBit x3.val = true ∧ (6 : Nat).testBit x5.val = true ∧ a ≠ x2 ∧ b ≠ x2 ∧ b ≠ x3 ∧ x2 ≠ x3 ∧ x2 ≠ x4 ∧ x3 ≠ x5 ∧ x4 ≠ x5; ∀ a b : Fin 3, fits a b ↔ (336 : Nat).testBit (3 * a.val + b.val) = true) := by
  decide

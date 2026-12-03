import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7635 : (let fits := fun (a b : Fin 3) => ∃ x2 x3 x4 : Fin 3, (6 : Nat).testBit a.val = true ∧ (6 : Nat).testBit b.val = true ∧ (5 : Nat).testBit x3.val = true ∧ (3 : Nat).testBit x4.val = true ∧ a ≠ x2 ∧ a ≠ x3 ∧ b ≠ x2 ∧ b ≠ x3 ∧ b ≠ x4 ∧ x3 ≠ x4; ∀ a b : Fin 3, fits a b ↔ (304 : Nat).testBit (3 * a.val + b.val) = true) := by
  decide +kernel

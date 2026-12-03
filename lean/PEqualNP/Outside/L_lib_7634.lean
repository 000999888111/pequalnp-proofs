import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7634 : (let fits := fun (a b : Fin 3) => ∃ x2 x3 x4 : Fin 3, (6 : Nat).testBit x2.val = true ∧ (3 : Nat).testBit x3.val = true ∧ a ≠ b ∧ a ≠ x2 ∧ a ≠ x4 ∧ b ≠ x2 ∧ x2 ≠ x3 ∧ x3 ≠ x4; ∀ a b : Fin 3, fits a b ↔ (78 : Nat).testBit (3 * a.val + b.val) = true) := by
  decide +kernel

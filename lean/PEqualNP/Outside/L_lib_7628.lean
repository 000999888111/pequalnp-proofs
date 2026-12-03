import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7628 : (let fits := fun (a b : Fin 3) => ∃ x2 x3 : Fin 3, (5 : Nat).testBit b.val = true ∧ (6 : Nat).testBit x3.val = true ∧ a ≠ x2 ∧ b ≠ x2 ∧ b ≠ x3 ∧ x2 ≠ x3; ∀ a b : Fin 3, fits a b ↔ (361 : Nat).testBit (3 * a.val + b.val) = true) := by
  decide +kernel

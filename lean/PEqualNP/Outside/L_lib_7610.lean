import Mathlib
import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_7610 : (let fits := fun (a b : Fin 3) => ∃ x2 x3 : Fin 3, (5 : Nat).testBit a.val = true ∧ (6 : Nat).testBit x2.val = true ∧ (5 : Nat).testBit x3.val = true ∧ a ≠ x2 ∧ b ≠ x3 ∧ x2 ≠ x3; ∀ a b : Fin 3, fits a b ↔ (455 : Nat).testBit (3 * a.val + b.val) = true) := by
  decide +kernel

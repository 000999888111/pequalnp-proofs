import Mathlib
import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_7649 : (let fits := fun (a b : Fin 3) => ∃ x2 x3 x4 x5 x6 : Fin 3, (3 : Nat).testBit x2.val = true ∧ (6 : Nat).testBit x3.val = true ∧ (5 : Nat).testBit x5.val = true ∧ (5 : Nat).testBit x6.val = true ∧ a ≠ x2 ∧ a ≠ x4 ∧ a ≠ x5 ∧ b ≠ x3 ∧ b ≠ x4 ∧ b ≠ x5 ∧ b ≠ x6 ∧ x2 ≠ x3 ∧ x3 ≠ x6; ∀ a b : Fin 3, fits a b ↔ (442 : Nat).testBit (3 * a.val + b.val) = true) := by
  decide +kernel

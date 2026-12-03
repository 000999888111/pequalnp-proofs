import Mathlib
import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_7696 : (let fits := fun (keep : Bool) (a b : Fin 3) => ∃ x2 x3 : Fin 3, (6 : Nat).testBit x2.val = true ∧ (3 : Nat).testBit x3.val = true ∧ a ≠ b ∧ a ≠ x2 ∧ b ≠ x2 ∧ b ≠ x3 ∧ (keep = false ∨ x2 ≠ x3); ∀ a b : Fin 3, (fits true a b ↔ (14 : Nat).testBit (3 * a.val + b.val) = true) ∧ ((fits false a b ∧ ¬ fits true a b) ↔ (64 : Nat).testBit (3 * a.val + b.val) = true)) := by
  decide +kernel

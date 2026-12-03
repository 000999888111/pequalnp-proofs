import Mathlib
import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_7671 : (let fits := fun (keep : Bool) (a b : Fin 3) => ∃ x2 x3 x4 x5 x6 : Fin 3, (6 : Nat).testBit a.val = true ∧ (5 : Nat).testBit x2.val = true ∧ (5 : Nat).testBit x5.val = true ∧ (5 : Nat).testBit x6.val = true ∧ (keep = false ∨ a ≠ b) ∧ a ≠ x3 ∧ a ≠ x6 ∧ b ≠ x5 ∧ b ≠ x6 ∧ x2 ≠ x3 ∧ x2 ≠ x4 ∧ x4 ≠ x5; ∀ a b : Fin 3, (fits true a b ↔ (168 : Nat).testBit (3 * a.val + b.val) = true) ∧ ((fits false a b ∧ ¬ fits true a b) ↔ (272 : Nat).testBit (3 * a.val + b.val) = true)) := by
  decide +kernel

import Mathlib
import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_7660 : (let fits := fun (keep : Bool) (a b : Fin 3) => ∃ x2 x3 x4 x5 : Fin 3, (6 : Nat).testBit a.val = true ∧ (5 : Nat).testBit b.val = true ∧ (6 : Nat).testBit x2.val = true ∧ (3 : Nat).testBit x3.val = true ∧ (3 : Nat).testBit x5.val = true ∧ a ≠ x4 ∧ b ≠ x2 ∧ x2 ≠ x3 ∧ x3 ≠ x4 ∧ x3 ≠ x5 ∧ (keep = false ∨ x4 ≠ x5); ∀ a b : Fin 3, (fits true a b ↔ (40 : Nat).testBit (3 * a.val + b.val) = true) ∧ ((fits false a b ∧ ¬ fits true a b) ↔ (320 : Nat).testBit (3 * a.val + b.val) = true)) := by
  decide +kernel

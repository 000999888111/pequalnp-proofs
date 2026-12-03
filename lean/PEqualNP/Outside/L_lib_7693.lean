import Mathlib
import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_7693 : (let fits := fun (keep : Bool) (a b : Fin 3) => ∃ x2 x3 x4 x5 x6 : Fin 3, (5 : Nat).testBit a.val = true ∧ (6 : Nat).testBit x2.val = true ∧ (5 : Nat).testBit x3.val = true ∧ (5 : Nat).testBit x4.val = true ∧ (6 : Nat).testBit x5.val = true ∧ (5 : Nat).testBit x6.val = true ∧ a ≠ x2 ∧ b ≠ x3 ∧ x2 ≠ x3 ∧ x2 ≠ x5 ∧ x3 ≠ x4 ∧ x4 ≠ x5 ∧ x4 ≠ x6 ∧ (keep = false ∨ x5 ≠ x6); ∀ a b : Fin 3, (fits true a b ↔ (6 : Nat).testBit (3 * a.val + b.val) = true) ∧ ((fits false a b ∧ ¬ fits true a b) ↔ (193 : Nat).testBit (3 * a.val + b.val) = true)) := by
  decide +kernel

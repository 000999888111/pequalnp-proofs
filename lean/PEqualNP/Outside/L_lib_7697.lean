import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7697 : (let fits := fun (keep : Bool) (a b : Fin 3) => ∃ x2 x3 x4 x5 x6 : Fin 3, (6 : Nat).testBit a.val = true ∧ (3 : Nat).testBit x2.val = true ∧ (3 : Nat).testBit x3.val = true ∧ (5 : Nat).testBit x5.val = true ∧ (3 : Nat).testBit x6.val = true ∧ a ≠ x2 ∧ b ≠ x3 ∧ x2 ≠ x4 ∧ x2 ≠ x6 ∧ x3 ≠ x4 ∧ x3 ≠ x5 ∧ x4 ≠ x5 ∧ (keep = false ∨ x4 ≠ x6); ∀ a b : Fin 3, (fits true a b ↔ (360 : Nat).testBit (3 * a.val + b.val) = true) ∧ ((fits false a b ∧ ¬ fits true a b) ↔ (144 : Nat).testBit (3 * a.val + b.val) = true)) := by
  intro fits
  simp only [fits]
  set_option synthInstance.maxHeartbeats 400000 in
  set_option synthInstance.maxSize 1000 in
  decide +kernel

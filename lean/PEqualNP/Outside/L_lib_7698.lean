import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7698

end PEqualNP.Outside.L_lib_7698

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_7698 : let fits := fun (keep : Bool) (a b : Fin 3) => ∃ x2 x3 x4 x5 x6 : Fin 3, (5 : Nat).testBit a.val = true ∧ (5 : Nat).testBit b.val = true ∧ (3 : Nat).testBit x3.val = true ∧ (3 : Nat).testBit x4.val = true ∧ (6 : Nat).testBit x5.val = true ∧ (keep = false ∨ a ≠ b) ∧ a ≠ x2 ∧ b ≠ x2 ∧ b ≠ x3 ∧ x2 ≠ x4 ∧ x2 ≠ x6 ∧ x3 ≠ x4 ∧ x3 ≠ x5 ∧ x5 ≠ x6; ∀ a b : Fin 3, (fits true a b ↔ (68 : Nat).testBit (3 * a.val + b.val) = true) ∧ ((fits false a b ∧ ¬ fits true a b) ↔ (257 : Nat).testBit (3 * a.val + b.val) = true) := by
  intro fits
  simp only [fits]
  decide +kernel

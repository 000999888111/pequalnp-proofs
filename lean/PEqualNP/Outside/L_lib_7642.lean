import PEqualNP.Defs

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_7642 : let fits := fun (a b : Fin 3) => ∃ x2 x3 x4 : Fin 3, (3 : Nat).testBit x3.val = true ∧ (5 : Nat).testBit x4.val = true ∧ a ≠ x2 ∧ b ≠ x3 ∧ b ≠ x4 ∧ x2 ≠ x3 ∧ x2 ≠ x4; ∀ a b : Fin 3, fits a b ↔ (510 : Nat).testBit (3 * a.val + b.val) = true := by
  decide +kernel

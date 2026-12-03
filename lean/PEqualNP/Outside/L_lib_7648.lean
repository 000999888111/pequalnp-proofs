import PEqualNP.Defs

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_7648 : let fits := fun (a b : Fin 3) => ∃ x2 x3 x4 x5 : Fin 3, (3 : Nat).testBit x3.val = true ∧ (6 : Nat).testBit x5.val = true ∧ a ≠ x2 ∧ a ≠ x5 ∧ b ≠ x2 ∧ b ≠ x3 ∧ x2 ≠ x3 ∧ x2 ≠ x4 ∧ x2 ≠ x5 ∧ x3 ≠ x4; ∀ a b : Fin 3, fits a b ↔ (295 : Nat).testBit (3 * a.val + b.val) = true := by
  decide +kernel

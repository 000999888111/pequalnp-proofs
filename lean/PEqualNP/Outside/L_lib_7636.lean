import PEqualNP.Defs

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_7636 : let fits := fun (a b : Fin 3) => ∃ x2 x3 x4 x5 : Fin 3, (5 : Nat).testBit x2.val = true ∧ (6 : Nat).testBit x3.val = true ∧ (6 : Nat).testBit x4.val = true ∧ (3 : Nat).testBit x5.val = true ∧ a ≠ x2 ∧ a ≠ x5 ∧ b ≠ x2 ∧ b ≠ x3 ∧ b ≠ x5 ∧ x2 ≠ x4 ∧ x3 ≠ x4; ∀ a b : Fin 3, fits a b ↔ (433 : Nat).testBit (3 * a.val + b.val) = true := by
  decide +kernel

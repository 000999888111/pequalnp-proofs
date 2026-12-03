import PEqualNP.Defs

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_7644 : let fits := fun (a b : Fin 3) => ∃ x2 x3 x4 x5 x6 : Fin 3, (3 : Nat).testBit b.val = true ∧ (5 : Nat).testBit x2.val = true ∧ (6 : Nat).testBit x3.val = true ∧ (5 : Nat).testBit x4.val = true ∧ (5 : Nat).testBit x6.val = true ∧ a ≠ x2 ∧ a ≠ x3 ∧ b ≠ x3 ∧ b ≠ x4 ∧ b ≠ x5 ∧ b ≠ x6 ∧ x2 ≠ x4 ∧ x3 ≠ x6 ∧ x4 ≠ x5; ∀ a b : Fin 3, fits a b ↔ (82 : Nat).testBit (3 * a.val + b.val) = true := by
  decide +kernel

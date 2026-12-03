import PEqualNP.Defs

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_7638 : let fits := fun (a b : Fin 3) => ∃ x2 x3 : Fin 3, (6 : Nat).testBit a.val = true ∧ (5 : Nat).testBit x2.val = true ∧ (3 : Nat).testBit x3.val = true ∧ a ≠ x2 ∧ b ≠ x2 ∧ b ≠ x3 ∧ x2 ≠ x3; ∀ a b : Fin 3, fits a b ↔ (312 : Nat).testBit (3 * a.val + b.val) = true := by
  decide +kernel

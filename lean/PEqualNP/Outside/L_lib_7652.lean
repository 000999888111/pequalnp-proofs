import PEqualNP.Defs

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_7652 : let fits := fun (a b : Fin 3) => ∃ x2 x3 x4 x5 x6 : Fin 3, (6 : Nat).testBit x3.val = true ∧ (3 : Nat).testBit x4.val = true ∧ (6 : Nat).testBit x5.val = true ∧ (3 : Nat).testBit x6.val = true ∧ a ≠ b ∧ a ≠ x2 ∧ a ≠ x3 ∧ a ≠ x6 ∧ b ≠ x2 ∧ x2 ≠ x4 ∧ x2 ≠ x5 ∧ x3 ≠ x4 ∧ x3 ≠ x5 ∧ x3 ≠ x6; ∀ a b : Fin 3, fits a b ↔ (106 : Nat).testBit (3 * a.val + b.val) = true := by
  set_option synthInstance.maxSize 4096 in
    decide +kernel

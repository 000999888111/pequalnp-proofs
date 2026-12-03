import PEqualNP.Defs

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_7650 : let fits := fun (a b : Fin 3) => ∃ x2 x3 x4 x5 x6 : Fin 3, (5 : Nat).testBit x2.val = true ∧ (6 : Nat).testBit x3.val = true ∧ (6 : Nat).testBit x5.val = true ∧ (5 : Nat).testBit x6.val = true ∧ a ≠ x2 ∧ a ≠ x3 ∧ b ≠ x3 ∧ b ≠ x4 ∧ b ≠ x6 ∧ x2 ≠ x4 ∧ x4 ≠ x5 ∧ x5 ≠ x6; ∀ a b : Fin 3, fits a b ↔ (350 : Nat).testBit (3 * a.val + b.val) = true := by
  set_option synthInstance.maxSize 4096 in
    decide +kernel

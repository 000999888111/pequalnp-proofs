import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7655 : let fits := fun (a b : Fin 3) => ∃ x2 x3 x4 x5 : Fin 3, (3 : Nat).testBit x2.val = true ∧ (3 : Nat).testBit x3.val = true ∧ (5 : Nat).testBit x4.val = true ∧ (6 : Nat).testBit x5.val = true ∧ a ≠ x3 ∧ a ≠ x5 ∧ b ≠ x2 ∧ b ≠ x4 ∧ x2 ≠ x3 ∧ x4 ≠ x5; ∀ a b : Fin 3, fits a b ↔ (486 : Nat).testBit (3 * a.val + b.val) = true := by
  decide

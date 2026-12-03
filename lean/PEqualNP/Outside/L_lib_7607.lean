import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7607 :
  let fits := fun (a b : Fin 3) => ∃ x2 x3 x4 : Fin 3, (5 : Nat).testBit a.val = true ∧ (5 : Nat).testBit b.val = true ∧ (3 : Nat).testBit x4.val = true ∧ a ≠ x4 ∧ b ≠ x2 ∧ x2 ≠ x3 ∧ x3 ≠ x4; ∀ a b : Fin 3, fits a b ↔ (325 : Nat).testBit (3 * a.val + b.val) = true := by
  decide

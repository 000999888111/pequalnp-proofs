import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7694 : (let fits := fun (keep : Bool) (a b : Fin 3) => ∃ x2 x3 : Fin 3, (3 : Nat).testBit a.val = true ∧ (5 : Nat).testBit x2.val = true ∧ (6 : Nat).testBit x3.val = true ∧ (keep = false ∨ a ≠ b) ∧ a ≠ x2 ∧ b ≠ x3 ∧ x2 ≠ x3; ∀ a b : Fin 3, (fits true a b ↔ (44 : Nat).testBit (3 * a.val + b.val) = true) ∧ ((fits false a b ∧ ¬ fits true a b) ↔ (17 : Nat).testBit (3 * a.val + b.val) = true)) := by
  set_option synthInstance.maxSize 8000 in
  decide +kernel

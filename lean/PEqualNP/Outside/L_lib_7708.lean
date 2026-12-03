import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7708 :
    let fits := fun (keep : Bool) (a b : Fin 3) => ∃ x2 x3 x4 : Fin 3, (5 : Nat).testBit x2.val = true ∧ (3 : Nat).testBit x3.val = true ∧ (5 : Nat).testBit x4.val = true ∧ a ≠ b ∧ a ≠ x2 ∧ a ≠ x3 ∧ a ≠ x4 ∧ (keep = false ∨ b ≠ x2) ∧ x2 ≠ x3 ∧ x3 ≠ x4; ∀ a b : Fin 3, (fits true a b ↔ (138 : Nat).testBit (3 * a.val + b.val) = true) ∧ ((fits false a b ∧ ¬ fits true a b) ↔ (100 : Nat).testBit (3 * a.val + b.val) = true) := by
  intro fits
  let inst : ∀ k a b, Decidable (fits k a b) := fun k a b => by dsimp only [fits]; infer_instance
  decide

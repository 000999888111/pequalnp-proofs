import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7707 :
    let fits := fun (keep : Bool) (a b : Fin 3) => ∃ x2 x3 : Fin 3, (3 : Nat).testBit a.val = true ∧ (5 : Nat).testBit x2.val = true ∧ (6 : Nat).testBit x3.val = true ∧ a ≠ x3 ∧ b ≠ x2 ∧ (keep = false ∨ x2 ≠ x3); ∀ a b : Fin 3, (fits true a b ↔ (55 : Nat).testBit (3 * a.val + b.val) = true) ∧ ((fits false a b ∧ ¬ fits true a b) ↔ (8 : Nat).testBit (3 * a.val + b.val) = true) := by
  intro fits
  let inst : ∀ k a b, Decidable (fits k a b) := fun k a b => by dsimp only [fits]; infer_instance
  decide

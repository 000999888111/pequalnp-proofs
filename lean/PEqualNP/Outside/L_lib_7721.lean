import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7721 :
    let fits := fun (keep : Bool) (a b : Fin 3) => ∃ x2 x3 x4 x5 : Fin 3, (3 : Nat).testBit a.val = true ∧ (3 : Nat).testBit b.val = true ∧ (5 : Nat).testBit x2.val = true ∧ (5 : Nat).testBit x4.val = true ∧ (6 : Nat).testBit x5.val = true ∧ a ≠ x2 ∧ b ≠ x3 ∧ b ≠ x4 ∧ x2 ≠ x3 ∧ (keep = false ∨ x3 ≠ x4) ∧ x3 ≠ x5 ∧ x4 ≠ x5; ∀ a b : Fin 3, (fits true a b ↔ (18 : Nat).testBit (3 * a.val + b.val) = true) ∧ ((fits false a b ∧ ¬ fits true a b) ↔ (8 : Nat).testBit (3 * a.val + b.val) = true) := by
  intro fits
  let inst : ∀ k a b, Decidable (fits k a b) := fun k a b => by dsimp only [fits]; infer_instance
  decide

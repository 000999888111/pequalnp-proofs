import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7717 :
    let fits := fun (keep : Bool) (a b : Fin 3) => ∃ x2 x3 x4 x5 : Fin 3, (5 : Nat).testBit a.val = true ∧ (6 : Nat).testBit x2.val = true ∧ (3 : Nat).testBit x3.val = true ∧ (5 : Nat).testBit x4.val = true ∧ (3 : Nat).testBit x5.val = true ∧ a ≠ x2 ∧ a ≠ x3 ∧ b ≠ x2 ∧ x2 ≠ x3 ∧ x2 ≠ x4 ∧ x3 ≠ x5 ∧ (keep = false ∨ x4 ≠ x5); ∀ a b : Fin 3, (fits true a b ↔ (320 : Nat).testBit (3 * a.val + b.val) = true) ∧ ((fits false a b ∧ ¬ fits true a b) ↔ (3 : Nat).testBit (3 * a.val + b.val) = true) := by
  intro fits
  let inst : ∀ k a b, Decidable (fits k a b) := fun k a b => by dsimp only [fits]; infer_instance
  decide

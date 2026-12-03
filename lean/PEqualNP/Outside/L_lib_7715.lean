import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7715 :
    let fits := fun (keep : Bool) (a b : Fin 3) => ∃ x2 x3 x4 x5 x6 : Fin 3, (6 : Nat).testBit x2.val = true ∧ (3 : Nat).testBit x3.val = true ∧ (6 : Nat).testBit x4.val = true ∧ (5 : Nat).testBit x6.val = true ∧ a ≠ x2 ∧ a ≠ x4 ∧ a ≠ x5 ∧ b ≠ x3 ∧ b ≠ x6 ∧ x2 ≠ x3 ∧ (keep = false ∨ x2 ≠ x4) ∧ x5 ≠ x6; ∀ a b : Fin 3, (fits true a b ↔ (7 : Nat).testBit (3 * a.val + b.val) = true) ∧ ((fits false a b ∧ ¬ fits true a b) ↔ (440 : Nat).testBit (3 * a.val + b.val) = true) := by
  intro fits
  let inst : ∀ k a b, Decidable (fits k a b) := fun k a b => by dsimp only [fits]; infer_instance
  decide

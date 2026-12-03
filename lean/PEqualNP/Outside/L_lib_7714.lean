import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7714 :
    let fits := fun (keep : Bool) (a b : Fin 3) => ∃ x2 x3 : Fin 3, (6 : Nat).testBit a.val = true ∧ (3 : Nat).testBit x2.val = true ∧ (5 : Nat).testBit x3.val = true ∧ a ≠ b ∧ a ≠ x2 ∧ a ≠ x3 ∧ b ≠ x2 ∧ (keep = false ∨ b ≠ x3); ∀ a b : Fin 3, (fits true a b ↔ (160 : Nat).testBit (3 * a.val + b.val) = true) ∧ ((fits false a b ∧ ¬ fits true a b) ↔ (64 : Nat).testBit (3 * a.val + b.val) = true) := by
  intro fits
  let inst : ∀ k a b, Decidable (fits k a b) := fun k a b => by dsimp only [fits]; infer_instance
  decide

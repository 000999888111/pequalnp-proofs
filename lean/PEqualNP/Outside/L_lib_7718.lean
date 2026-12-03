import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7718 :
    let fits := fun (keep : Bool) (a b : Fin 3) => ∃ x2 x3 x4 x5 : Fin 3, (3 : Nat).testBit a.val = true ∧ (5 : Nat).testBit x2.val = true ∧ (3 : Nat).testBit x3.val = true ∧ (3 : Nat).testBit x4.val = true ∧ (3 : Nat).testBit x5.val = true ∧ a ≠ x3 ∧ a ≠ x4 ∧ b ≠ x2 ∧ b ≠ x3 ∧ x2 ≠ x4 ∧ x2 ≠ x5 ∧ (keep = false ∨ x4 ≠ x5); ∀ a b : Fin 3, (fits true a b ↔ (17 : Nat).testBit (3 * a.val + b.val) = true) ∧ ((fits false a b ∧ ¬ fits true a b) ↔ (4 : Nat).testBit (3 * a.val + b.val) = true) := by
  intro fits
  let inst : ∀ k a b, Decidable (fits k a b) := fun k a b => by dsimp only [fits]; infer_instance
  decide

import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7706 :
    let fits := fun (keep : Bool) (a b : Fin 3) => ∃ x2 x3 x4 x5 : Fin 3, (5 : Nat).testBit x2.val = true ∧ (3 : Nat).testBit x3.val = true ∧ (3 : Nat).testBit x4.val = true ∧ a ≠ b ∧ a ≠ x3 ∧ a ≠ x4 ∧ b ≠ x2 ∧ (keep = false ∨ x2 ≠ x4) ∧ x2 ≠ x5 ∧ x3 ≠ x5; ∀ a b : Fin 3, (fits true a b ↔ (206 : Nat).testBit (3 * a.val + b.val) = true) ∧ ((fits false a b ∧ ¬ fits true a b) ↔ (32 : Nat).testBit (3 * a.val + b.val) = true) := by
  intro fits
  let inst : ∀ k a b, Decidable (fits k a b) := fun k a b => by dsimp only [fits]; infer_instance
  decide

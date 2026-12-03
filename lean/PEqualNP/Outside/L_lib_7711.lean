import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7711 :
    let fits := fun (keep : Bool) (a b : Fin 3) => ∃ x2 x3 x4 : Fin 3, (5 : Nat).testBit x3.val = true ∧ (6 : Nat).testBit x4.val = true ∧ a ≠ x3 ∧ b ≠ x2 ∧ b ≠ x4 ∧ x2 ≠ x3 ∧ (keep = false ∨ x2 ≠ x4); ∀ a b : Fin 3, (fits true a b ↔ (127 : Nat).testBit (3 * a.val + b.val) = true) ∧ ((fits false a b ∧ ¬ fits true a b) ↔ (384 : Nat).testBit (3 * a.val + b.val) = true) := by
  intro fits
  let inst : ∀ k a b, Decidable (fits k a b) := fun k a b => by dsimp only [fits]; infer_instance
  decide

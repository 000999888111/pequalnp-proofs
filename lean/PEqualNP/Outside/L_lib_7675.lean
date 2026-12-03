import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7675 :
    let fits := fun (keep : Bool) (a b : Fin 3) => ∃ x2 x3 x4 x5 x6 : Fin 3, (6 : Nat).testBit a.val = true ∧ (3 : Nat).testBit x2.val = true ∧ (6 : Nat).testBit x3.val = true ∧ (5 : Nat).testBit x5.val = true ∧ (6 : Nat).testBit x6.val = true ∧ a ≠ b ∧ a ≠ x4 ∧ a ≠ x5 ∧ a ≠ x6 ∧ b ≠ x2 ∧ (keep = false ∨ b ≠ x6) ∧ x2 ≠ x3 ∧ x3 ≠ x4 ∧ x3 ≠ x5; ∀ a b : Fin 3, (fits true a b ↔ (72 : Nat).testBit (3 * a.val + b.val) = true) ∧ ((fits false a b ∧ ¬ fits true a b) ↔ (160 : Nat).testBit (3 * a.val + b.val) = true) := by
  intro fits a b
  have h1 : fits true a b ↔ (72 : Nat).testBit (3 * a.val + b.val) = true := by
    dsimp only [fits]; fin_cases a <;> fin_cases b <;> decide
  refine ⟨h1, ?_⟩
  rw [h1]
  dsimp only [fits]
  fin_cases a <;> fin_cases b <;> decide

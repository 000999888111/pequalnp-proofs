import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7679 :
    let fits := fun (keep : Bool) (a b : Fin 3) => ∃ x2 x3 x4 x5 : Fin 3, (6 : Nat).testBit b.val = true ∧ (3 : Nat).testBit x2.val = true ∧ (3 : Nat).testBit x4.val = true ∧ a ≠ b ∧ a ≠ x2 ∧ a ≠ x5 ∧ b ≠ x2 ∧ b ≠ x3 ∧ b ≠ x4 ∧ b ≠ x5 ∧ x2 ≠ x3 ∧ (keep = false ∨ x2 ≠ x4); ∀ a b : Fin 3, (fits true a b ↔ (36 : Nat).testBit (3 * a.val + b.val) = true) ∧ ((fits false a b ∧ ¬ fits true a b) ↔ (128 : Nat).testBit (3 * a.val + b.val) = true) := by
  intro fits a b
  have h1 : fits true a b ↔ (36 : Nat).testBit (3 * a.val + b.val) = true := by
    dsimp only [fits]; fin_cases a <;> fin_cases b <;> decide
  refine ⟨h1, ?_⟩
  rw [h1]
  dsimp only [fits]
  fin_cases a <;> fin_cases b <;> decide

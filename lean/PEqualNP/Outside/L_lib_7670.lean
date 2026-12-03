import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7670 :
    let fits := fun (keep : Bool) (a b : Fin 3) => ∃ x2 x3 x4 : Fin 3, (6 : Nat).testBit a.val = true ∧ (3 : Nat).testBit b.val = true ∧ (5 : Nat).testBit x4.val = true ∧ a ≠ x2 ∧ a ≠ x3 ∧ b ≠ x2 ∧ b ≠ x4 ∧ x2 ≠ x3 ∧ (keep = false ∨ x2 ≠ x4); ∀ a b : Fin 3, (fits true a b ↔ (208 : Nat).testBit (3 * a.val + b.val) = true) ∧ ((fits false a b ∧ ¬ fits true a b) ↔ (8 : Nat).testBit (3 * a.val + b.val) = true) := by
  have ex3 : ∀ (P : Fin 3 → Prop), (∃ x : Fin 3, P x) ↔ P 0 ∨ P 1 ∨ P 2 := fun P =>
    ⟨fun ⟨x, hx⟩ => by fin_cases x; exact Or.inl hx; exact Or.inr (Or.inl hx); exact Or.inr (Or.inr hx),
     fun h => by rcases h with h | h | h; exact ⟨0, h⟩; exact ⟨1, h⟩; exact ⟨2, h⟩⟩
  intro fits a b
  dsimp only [fits]
  fin_cases a <;> fin_cases b <;> (simp [ex3]; try decide)

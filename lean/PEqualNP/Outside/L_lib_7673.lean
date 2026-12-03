import Mathlib

theorem PEqualNP.Outside.L_lib_7673 :
    let fits := fun (keep : Bool) (a b : Fin 3) => ∃ x2 x3 x4 x5 x6 : Fin 3, (3 : Nat).testBit a.val = true ∧ (3 : Nat).testBit x3.val = true ∧ (3 : Nat).testBit x4.val = true ∧ (6 : Nat).testBit x5.val = true ∧ (5 : Nat).testBit x6.val = true ∧ (keep = false ∨ a ≠ b) ∧ a ≠ x2 ∧ a ≠ x3 ∧ a ≠ x6 ∧ b ≠ x4 ∧ x2 ≠ x3 ∧ x2 ≠ x5 ∧ x3 ≠ x6 ∧ x4 ≠ x5; ∀ a b : Fin 3, (fits true a b ↔ (38 : Nat).testBit (3 * a.val + b.val) = true) ∧ ((fits false a b ∧ ¬ fits true a b) ↔ (16 : Nat).testBit (3 * a.val + b.val) = true) := by
  dsimp only
  intro a b
  have expand (p : Fin 3 → Prop) : (∃ x, p x) ↔ p 0 ∨ p 1 ∨ p 2 := by
    constructor
    · rintro ⟨x, hx⟩
      fin_cases x
      · exact Or.inl hx
      · exact Or.inr (Or.inl hx)
      · exact Or.inr (Or.inr hx)
    · rintro (h | h | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
  fin_cases a <;> fin_cases b <;> simp (config := { decide := true }) [expand]

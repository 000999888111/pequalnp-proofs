import Mathlib

namespace PEqualNP.Outside.L_lib_7691

private theorem existsFinThree (p : Fin 3 → Prop) :
    (∃ i, p i) ↔ p 0 ∨ p 1 ∨ p 2 := by
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)
  · rintro (h | h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩

end PEqualNP.Outside.L_lib_7691

theorem PEqualNP.Outside.L_lib_7691 :
    let fits := fun (keep : Bool) (a b : Fin 3) => ∃ x2 x3 x4 x5 x6 : Fin 3, (3 : Nat).testBit b.val = true ∧ (6 : Nat).testBit x5.val = true ∧ (5 : Nat).testBit x6.val = true ∧ a ≠ x2 ∧ b ≠ x2 ∧ b ≠ x3 ∧ b ≠ x5 ∧ x2 ≠ x4 ∧ x3 ≠ x4 ∧ x3 ≠ x5 ∧ x3 ≠ x6 ∧ (keep = false ∨ x5 ≠ x6); ∀ a b : Fin 3, (fits true a b ↔ (73 : Nat).testBit (3 * a.val + b.val) = true) ∧ ((fits false a b ∧ ¬ fits true a b) ↔ (146 : Nat).testBit (3 * a.val + b.val) = true) := by
  dsimp only
  intro a b
  fin_cases a <;> fin_cases b <;>
    simp (config := { decide := true }) [PEqualNP.Outside.L_lib_7691.existsFinThree]

import Mathlib

theorem PEqualNP.Outside.L_lib_7641 :
    let fits := fun (a b : Fin 3) => ∃ x2 x3 x4 x5 x6 : Fin 3, (3 : Nat).testBit a.val = true ∧ (3 : Nat).testBit b.val = true ∧ (5 : Nat).testBit x2.val = true ∧ (3 : Nat).testBit x3.val = true ∧ (6 : Nat).testBit x4.val = true ∧ a ≠ x2 ∧ b ≠ x3 ∧ b ≠ x5 ∧ x2 ≠ x4 ∧ x2 ≠ x5 ∧ x2 ≠ x6 ∧ x3 ≠ x4 ∧ x4 ≠ x6; ∀ a b : Fin 3, fits a b ↔ (26 : Nat).testBit (3 * a.val + b.val) = true := by
  dsimp only
  intro a b
  fin_cases a <;> fin_cases b <;> simp +decide

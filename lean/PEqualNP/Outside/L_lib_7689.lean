import Mathlib

theorem PEqualNP.Outside.L_lib_7689 :
  let fits := fun (keep : Bool) (a b : Fin 3) => ∃ x2 x3 x4 x5 x6 : Fin 3, (6 : Nat).testBit b.val = true ∧ (5 : Nat).testBit x2.val = true ∧ (3 : Nat).testBit x3.val = true ∧ (6 : Nat).testBit x4.val = true ∧ (6 : Nat).testBit x5.val = true ∧ a ≠ x2 ∧ a ≠ x4 ∧ b ≠ x2 ∧ b ≠ x5 ∧ b ≠ x6 ∧ x2 ≠ x3 ∧ x2 ≠ x5 ∧ x2 ≠ x6 ∧ (keep = false ∨ x3 ≠ x4); ∀ a b : Fin 3, (fits true a b ↔ (48 : Nat).testBit (3 * a.val + b.val) = true) ∧ ((fits false a b ∧ ¬ fits true a b) ↔ (384 : Nat).testBit (3 * a.val + b.val) = true) := by
  dsimp only
  intro a b
  fin_cases a <;> fin_cases b <;>
    simp (config := { decide := true })

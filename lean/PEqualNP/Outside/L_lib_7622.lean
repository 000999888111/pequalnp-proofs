import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7622 : (let fits := fun (a b : Fin 3) => ∃ x2 x3 x4 x5 x6 : Fin 3, (3 : Nat).testBit b.val = true ∧ (5 : Nat).testBit x2.val = true ∧ (3 : Nat).testBit x3.val = true ∧ (5 : Nat).testBit x4.val = true ∧ (6 : Nat).testBit x6.val = true ∧ a ≠ x3 ∧ a ≠ x5 ∧ b ≠ x3 ∧ b ≠ x4 ∧ x2 ≠ x4 ∧ x2 ≠ x6 ∧ x5 ≠ x6; ∀ a b : Fin 3, fits a b ↔ (209 : Nat).testBit (3 * a.val + b.val) = true) := by
  dsimp only
  intro a b
  fin_cases a <;> fin_cases b <;> simp [Fin.exists_fin_succ, Fin.exists_fin_zero] <;> decide

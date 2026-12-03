import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7613 : (let fits := fun (a b : Fin 3) => ∃ x2 x3 : Fin 3, (3 : Nat).testBit a.val = true ∧ (6 : Nat).testBit b.val = true ∧ a ≠ b ∧ a ≠ x3 ∧ b ≠ x2 ∧ x2 ≠ x3; ∀ a b : Fin 3, fits a b ↔ (38 : Nat).testBit (3 * a.val + b.val) = true) := by
  decide +kernel

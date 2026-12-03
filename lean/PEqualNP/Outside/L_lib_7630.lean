import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7630 : (let fits := fun (a b : Fin 3) => ∃ x2 x3 x4 x5 : Fin 3, (5 : Nat).testBit x2.val = true ∧ (6 : Nat).testBit x5.val = true ∧ a ≠ b ∧ a ≠ x2 ∧ b ≠ x4 ∧ b ≠ x5 ∧ x2 ≠ x3 ∧ x2 ≠ x4 ∧ x3 ≠ x5; ∀ a b : Fin 3, fits a b ↔ (238 : Nat).testBit (3 * a.val + b.val) = true) := by
  decide +kernel

import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7632 : (let fits := fun (a b : Fin 3) => ∃ x2 x3 x4 x5 : Fin 3, (6 : Nat).testBit x3.val = true ∧ (3 : Nat).testBit x4.val = true ∧ a ≠ x2 ∧ a ≠ x5 ∧ b ≠ x2 ∧ b ≠ x3 ∧ b ≠ x4 ∧ x2 ≠ x4 ∧ x3 ≠ x5; ∀ a b : Fin 3, fits a b ↔ (319 : Nat).testBit (3 * a.val + b.val) = true) := by
  decide +kernel

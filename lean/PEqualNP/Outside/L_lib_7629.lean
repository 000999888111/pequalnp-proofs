import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7629 : (let fits := fun (a b : Fin 3) => ∃ x2 x3 x4 x5 : Fin 3, (5 : Nat).testBit a.val = true ∧ (5 : Nat).testBit b.val = true ∧ (5 : Nat).testBit x2.val = true ∧ (3 : Nat).testBit x4.val = true ∧ a ≠ b ∧ a ≠ x3 ∧ a ≠ x4 ∧ a ≠ x5 ∧ b ≠ x2 ∧ b ≠ x4 ∧ x2 ≠ x3 ∧ x4 ≠ x5; ∀ a b : Fin 3, fits a b ↔ (68 : Nat).testBit (3 * a.val + b.val) = true) := by
  decide +kernel

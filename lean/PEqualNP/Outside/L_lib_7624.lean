import Mathlib.Data.Fin.Basic
import Mathlib.Data.Nat.Bitwise
import PEqualNP.Defs

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_7624 :
    let fits := fun (a b : Fin 3) => ∃ x2 x3 x4 : Fin 3, (6 : Nat).testBit x2.val = true ∧ (6 : Nat).testBit x3.val = true ∧ (5 : Nat).testBit x4.val = true ∧ a ≠ x2 ∧ a ≠ x3 ∧ b ≠ x2 ∧ b ≠ x4 ∧ x2 ≠ x3 ∧ x2 ≠ x4; ∀ a b : Fin 3, fits a b ↔ (7 : Nat).testBit (3 * a.val + b.val) = true := by
  dsimp only
  decide

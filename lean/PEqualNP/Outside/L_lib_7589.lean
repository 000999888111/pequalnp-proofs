import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7589 : (∀ f1 f2 cv : ZMod 3, f1 ≠ f2 →
  (cv ≠ f1 ∧ cv ≠ f2 ↔ cv = -(f1 + f2)) ∧
  f1 - (f2 - f1) = -(f1 + f2) ∧
  f2 + (f2 - f1) = -(f1 + f2) ∧
  (-(f1 + f2) - f1) ^ 2 = 1 ∧
  (f2 - -(f1 + f2)) ^ 2 = 1) := by
  decide

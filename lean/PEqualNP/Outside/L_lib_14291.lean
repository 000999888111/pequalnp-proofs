import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_14291 : (let q3 : ZMod 3 → ZMod 3 → ZMod 3 := fun a b => a * a + a * b + b * b - 1;
∀ a b : ZMod 3,
  (a - b) * (a - b) = a * a + a * b + b * b ∧
  (q3 a b = 0 ↔ a ≠ b) ∧
  a * q3 a b = a * b * (a + b) ∧
  (a ≠ b → a * b * (a + b) = 0 ∧ (a - b) * (a - b) = 1)) := by
  decide

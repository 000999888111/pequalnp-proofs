import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7563 : ((∀ a : ZMod 3, a ≠ 0 ↔ a ^ 2 = 1) ∧
(∀ a : ZMod 3, a ^ 3 = a) ∧
(∀ u v w : ZMod 3, v - u + w ≠ 0 ↔ (v - u + w) ^ 2 = 1) ∧
(∀ d r : ZMod 3, r ≠ 0 → (d ≠ r ↔ d ^ 2 + r * d = 0))) := by
  decide

import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_14287 : (∀ k1 k2 a b w : ZMod 3,
  2 * k1 - (2 * k1 - a) = a ∧
  (2 * k1 - a = a ↔ a = k1) ∧
  (a ≠ k1 → 2 * k1 - a ≠ k1 ∧ 2 * k1 - a ≠ a) ∧
  (k2 - k1 = -w → (2 * k2 - b) - (2 * k1 - a) + w = -(b - a + w))) := by
  decide

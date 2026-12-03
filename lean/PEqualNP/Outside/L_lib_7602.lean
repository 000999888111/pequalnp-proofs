import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7602 : (∀ cu cw cv w1 w2 r : ZMod 3,
  cv - cu = r →
  (r ≠ w1 + w2 →
    ((cw - cu ≠ w1 ∧ cv - cw ≠ w2) ↔ cw - cu = w2 - w1 - r) ∧
    (cw - cu ≠ w1 ∧ cv - cw ≠ w2 →
      cw - cu - w1 = -(r - w1 - w2) ∧ cv - cw - w2 = -(r - w1 - w2))) ∧
  (r = w1 + w2 →
    ((cw - cu ≠ w1 ∧ cv - cw ≠ w2) ↔ cw - cu ≠ w1))) := by
  decide +kernel

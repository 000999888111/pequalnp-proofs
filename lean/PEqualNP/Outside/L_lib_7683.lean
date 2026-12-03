import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7683 : (let pairDot : ZMod 3 → ZMod 3 → ℤ := fun a b => if a = b then (2 : ℤ) else -1;
(∀ a b c : ZMod 3,
  pairDot a c + pairDot b c - pairDot a b ≤ 2 ∧
  (a ≠ b → pairDot a c + pairDot b c = 1 ∨ pairDot a c + pairDot b c = -2) ∧
  (pairDot a b + pairDot b c + pairDot a c = -3 ∨
   pairDot a b + pairDot b c + pairDot a c = 0 ∨
   pairDot a b + pairDot b c + pairDot a c = 6)) ∧
(∀ a b c d : ZMod 3,
  -3 ≤ pairDot a b + pairDot a c + pairDot a d + pairDot b c + pairDot b d + pairDot c d)) := by
  decide

import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7687 : (∀ {R : Type} [CommRing R] (x y : R),
  (1 - x - y) * ((x - y) ^ 2 - 1) + (x - y) * (x ^ 2 - x) + (y - x) * (y ^ 2 - y) = x + y - 1) := by
  intros
  ring

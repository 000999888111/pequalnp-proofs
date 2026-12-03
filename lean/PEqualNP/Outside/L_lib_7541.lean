import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7541 : (∀ {R : Type} [CommRing R] (s0 s1 s2 : R),
  (s1 - s0) * (s2 - s0) * (s2 - s1) =
    (s0 ^ 2 - 1) * (s2 - s1) + (s1 ^ 2 - 1) * (s0 - s2) + (s2 ^ 2 - 1) * (s1 - s0)) := by
  intro R _ s0 s1 s2
  ring

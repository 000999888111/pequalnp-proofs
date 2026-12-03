import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7585 :
∀ {R : Type} [CommRing R] (x y z : R),
  z ^ 2 - 1 = (z + x * y) * (z - x * y) + (x ^ 2 - 1) * y ^ 2 + (y ^ 2 - 1) := by
  intro R _ x y z
  ring

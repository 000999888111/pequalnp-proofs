import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7555 : ∀ {R : Type} [CommRing R] (w u : R),
  (w + (1 - w ^ 2) * u) ^ 2 - 1 =
    (1 - w ^ 2) ^ 2 * (u ^ 2 - 1) + (w - 2 * u) * (w ^ 3 - w) := by
  intro R inst w u
  ring

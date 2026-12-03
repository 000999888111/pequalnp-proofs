import PEqualNP.Defs

set_option maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_lib_7556 : ∀ {R : Type} [CommRing R] (w1 w2 u1 u2 : R),
  (w1 - w2) * (u1 - w2) * (w1 - u2) =
    (w1 * u1 + w2 * u2 - w1 * w2 - u1 * u2 * w1 ^ 2 * w2 ^ 2) *
      ((w1 + (1 - w1 ^ 2) * u1) - (w2 + (1 - w2 ^ 2) * u2)) +
    u1 * (u1 - w2 + w2 ^ 2 * u2 * (1 - w1 * u1)) * (w1 ^ 3 - w1) -
    u2 * (u2 - w1 + w1 ^ 2 * u1 * (1 - w2 * u2)) * (w2 ^ 3 - w2) := by
  intro R _ w1 w2 u1 u2
  ring

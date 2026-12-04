import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_18956 :
    ∀ {R : Type} [CommRing R], (3 : R) = 0 →
      ∀ (a x b y u v : R),
        let q : R → R → R := fun r s => r ^ 2 + r * s + s ^ 2 - 1;
        (y - u) * q a x + (v - y) * q x b + (x - v) * q b y -
          (a + x + v) * q a y + (a + x + v) * q a u + (x - v) * q x u +
          (y - x) * q b v + (a - y) * q y v + (x - a) * q u v -
          (x ^ 3 - x) + (y ^ 3 - y) =
        u + v - x - y := by
  intro R _ h3 a x b y u v q
  simp only [q]
  linear_combination (u ^ 2 * x - v * y ^ 2) * h3

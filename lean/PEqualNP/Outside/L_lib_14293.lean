import PEqualNP.Defs

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_14293 : (let qZ : ℤ → ℤ → ℤ := fun x y => x * x + x * y + y * y - 1;
 ∀ u v w : ℤ, w * qZ u v - v * qZ u w = (w - v) * (u * u - v * w - 1)) ∧
(let q3 : ZMod 3 → ZMod 3 → ZMod 3 := fun x y => x * x + x * y + y * y - 1;
 ∀ u v w : ZMod 3,
  w * q3 u v - v * q3 u w = (w - v) * (u * u - v * w - 1) ∧
  (u ≠ v → u ≠ w → v ≠ w → u * u - v * w - 1 = 0 ∧ u + v + w = 0)) := by
  dsimp only
  constructor
  · intro u v w
    ring
  · intro u v w
    constructor
    · ring
    · revert u v w
      decide +kernel

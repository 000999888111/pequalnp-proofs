import PEqualNP.Defs

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem PEqualNP.Outside.L_lib_7371 : ∀ (c : ZMod 6 → Fin 3) (p : Fin 3),
  (∀ i : ZMod 6, c i ≠ c (i + 1)) → p ≠ c 0 →
  let z : ZMod 6 → ℤ := fun i => if c (i - 1) = c (i + 1) then 1 else -1
  let p1 : ℤ := if c 1 = p then 1 else -1
  let p5 : ℤ := if c 5 = p then 1 else -1
  p1 * p5 = z 0 ∧
  (p1 + p5) * (z 2 - z 4) = 0 ∧
  (p1 - p5) * (1 - z 1 + z 2 + z 3 + z 4 - z 5) = 0 := by
  decide +kernel

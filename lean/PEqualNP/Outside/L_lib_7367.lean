import Mathlib

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem PEqualNP.Outside.L_lib_7367 : ∀ (c : ZMod 7 → Fin 3), (∀ i : ZMod 7, c i ≠ c (i + 1)) → let z : ZMod 7 → ℤ := fun i => if c (i - 1) = c (i + 1) then 1 else -1; let S : ℤ := Finset.univ.sum (fun i : ZMod 7 => z i); Finset.univ.prod (fun i : ZMod 7 => z i) = -1 ∧ (S = -3 ∨ S = 1) ∧ (S ^ 2 + 2 * S - 3 = 0) ∧ (∀ i : ZMod 7, (1 + z i) * (z (i + 1) * z (i - 1) + z (i + 2) + z (i + 3) + z (i + 4) + z (i + 5) + 1) = 0) := by
  decide +kernel

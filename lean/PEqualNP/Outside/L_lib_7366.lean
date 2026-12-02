import Mathlib
import PEqualNP.Defs

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_7366 : (∀ (c : ZMod 6 → Fin 3), (∀ i : ZMod 6, c i ≠ c (i + 1)) → let z : ZMod 6 → ℤ := fun i => if c (i - 1) = c (i + 1) then 1 else -1; let S : ℤ := Finset.univ.sum (fun i : ZMod 6 => z i); Finset.univ.prod (fun i : ZMod 6 => z i) = 1 ∧ (∀ i : ZMod 6, (1 + z i) * (z (i + 2) - z (i + 4)) = 0) ∧ (S = -6 ∨ S = -2 ∨ S = 2 ∨ S = 6)) := by
  decide +kernel

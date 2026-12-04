import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_14696 : (let eqI : ZMod 3 → ZMod 3 → ℤ := fun a b => if a = b then (1 : ℤ) else 0;
∀ c : Fin 4 → ZMod 3, c 0 ≠ c 1 → c 1 ≠ c 2 → c 2 ≠ c 3 →
  (1 - eqI (c 0) (c 2)) * (1 - eqI (c 1) (c 3)) = eqI (c 0) (c 3) ∧
  eqI (c 0) (c 3) + eqI (c 0) (c 2) + eqI (c 1) (c 3) = 1 + eqI (c 0) (c 2) * eqI (c 1) (c 3) ∧
  1 ≤ eqI (c 0) (c 3) + eqI (c 0) (c 2) + eqI (c 1) (c 3) ∧
  eqI (c 0) (c 3) + eqI (c 0) (c 2) + eqI (c 1) (c 3) ≤ 2) := by
  decide +kernel

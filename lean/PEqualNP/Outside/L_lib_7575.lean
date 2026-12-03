import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7575 : (let edge : Fin 3 → Fin 3 → Bool := fun a b => decide (a ≠ b);
let series := fun (r s : Fin 3 → Fin 3 → Bool) (a b : Fin 3) => (r a 0 && s 0 b) || (r a 1 && s 1 b) || (r a 2 && s 2 b);
∀ a b : (Fin 3), series edge edge a b = true) := by
  decide

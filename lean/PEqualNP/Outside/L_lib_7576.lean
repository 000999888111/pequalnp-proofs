import Mathlib

theorem PEqualNP.Outside.L_lib_7576 :
    let edge : Fin 3 → Fin 3 → Bool := fun a b => decide (a ≠ b);
    let wire : Fin 3 → Fin 3 → Bool := fun a b => decide (a = b);
    let series := fun (r s : Fin 3 → Fin 3 → Bool) (a b : Fin 3) => (r a 0 && s 0 b) || (r a 1 && s 1 b) || (r a 2 && s 2 b);
    ∀ a b : (Fin 3), series wire edge a b = edge a b := by
  intro edge wire series a b
  fin_cases a <;> fin_cases b <;> rfl

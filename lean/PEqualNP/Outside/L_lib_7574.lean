import Mathlib

theorem PEqualNP.Outside.L_lib_7574 :
    let edge : Fin 3 → Fin 3 → Bool := fun a b => decide (a ≠ b);
    let wire : Fin 3 → Fin 3 → Bool := fun a b => decide (a = b);
    ∀ a b : (Fin 3), edge a b = !wire a b := by
  intro edge wire a b
  change decide (a ≠ b) = Bool.not (decide (a = b))
  by_cases h : a = b <;> simp [h]

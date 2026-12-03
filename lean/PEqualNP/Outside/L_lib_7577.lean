import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7577 :
    let edge : Fin 3 → Fin 3 → Bool := fun a b => decide (a ≠ b);
    let wire : Fin 3 → Fin 3 → Bool := fun a b => decide (a = b);
    let parallel := fun (r s : Fin 3 → Fin 3 → Bool) (a b : Fin 3) => r a b && s a b;
    ∀ a b : (Fin 3), parallel edge wire a b = false := by
  decide

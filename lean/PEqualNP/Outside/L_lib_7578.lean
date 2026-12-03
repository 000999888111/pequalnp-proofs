import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7578 :
    let edge : Fin 3 → Fin 3 → Bool := fun a b => decide (a ≠ b);
    let series := fun (r s : Fin 3 → Fin 3 → Bool) (a b : Fin 3) => (r a 0 && s 0 b) || (r a 1 && s 1 b) || (r a 2 && s 2 b);
    let parallel := fun (r s : Fin 3 → Fin 3 → Bool) (a b : Fin 3) => r a b && s a b;
    ∀ a b : (Fin 3), parallel edge (series edge edge) a b = edge a b := by
  decide

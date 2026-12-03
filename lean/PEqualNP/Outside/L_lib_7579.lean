import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7579 :
    let full : Fin 3 → Fin 3 → Bool := fun _ _ => true;
    let parallel := fun (r s : Fin 3 → Fin 3 → Bool) (a b : Fin 3) => r a b && s a b;
    ∀ (r : (Fin 3 → Fin 3 → Bool)) (a b : (Fin 3)), parallel r full a b = r a b := by
  intro full parallel r a b
  simp only [parallel, full, Bool.and_true]

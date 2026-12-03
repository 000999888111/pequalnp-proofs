import Mathlib

theorem PEqualNP.Outside.L_lib_7583 :
    let series := fun (r s : Fin 3 → Fin 3 → Bool) (a b : Fin 3) => (r a 0 && s 0 b) || (r a 1 && s 1 b) || (r a 2 && s 2 b);
    let parallel := fun (r s : Fin 3 → Fin 3 → Bool) (a b : Fin 3) => r a b && s a b;
    ∀ (r s t : (Fin 3 → Fin 3 → Bool)) (a b : (Fin 3)), series (parallel r s) t a b = true → series r t a b = true := by
  dsimp only
  intro r s t a b h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h ⊢
  tauto

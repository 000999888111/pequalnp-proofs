import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7582 :
    let series := fun (r s : Fin 3 → Fin 3 → Bool) (a b : Fin 3) => (r a 0 && s 0 b) || (r a 1 && s 1 b) || (r a 2 && s 2 b);
    ∀ (r s : (Fin 3 → Fin 3 → Bool)) (a b : (Fin 3)), series r s a b = true ↔ ∃ c : (Fin 3), r a c = true ∧ s c b = true := by
  dsimp only
  intro r s a b
  constructor
  · intro h
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
    · exact ⟨0, h1, h2⟩
    · exact ⟨1, h1, h2⟩
    · exact ⟨2, h1, h2⟩
  · rintro ⟨c, h1, h2⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true]
    fin_cases c
    · exact Or.inl (Or.inl ⟨h1, h2⟩)
    · exact Or.inl (Or.inr ⟨h1, h2⟩)
    · exact Or.inr ⟨h1, h2⟩

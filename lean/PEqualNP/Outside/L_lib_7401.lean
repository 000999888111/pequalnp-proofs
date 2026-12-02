import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7401 : ∀ (k : ℕ) (c₀ c : Fin k → Fin 3),
  (∃ cR : Fin 3 → Fin 3,
    (∀ x y : Fin 3, x ≠ y → cR x ≠ cR y) ∧
    (∀ (t : Fin k) (x : Fin 3), x ≠ c₀ t → c t ≠ cR x)) ↔
  (∃ σ : Equiv.Perm (Fin 3), ∀ t : Fin k, c t = σ (c₀ t)) := by
  intro k c₀ c
  constructor
  · rintro ⟨cR, hR, hAvoid⟩
    have hInj : Function.Injective cR := by
      intro x y hEq
      by_contra hNe
      exact hR x y hNe hEq
    have hSurj : Function.Surjective cR := Finite.injective_iff_surjective.mp hInj
    refine ⟨Equiv.ofBijective cR ⟨hInj, hSurj⟩, fun t => ?_⟩
    obtain ⟨x, hx⟩ := hSurj (c t)
    have hAt : x = c₀ t := by
      by_contra hNe
      exact hAvoid t x hNe hx.symm
    change c t = cR (c₀ t)
    rw [← hAt]
    exact hx.symm
  · rintro ⟨σ, hσ⟩
    refine ⟨σ, fun x y hNe hEq => hNe (σ.injective hEq), ?_⟩
    intro t x hNe hEq
    exact hNe (σ.injective ((hσ t).symm.trans hEq)).symm

import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_780 : ∀ (n : ℕ) (A B H T : (Fin n → Bool) → Bool),
  ((∀ x : Fin n → Bool, (A x || (B x && !H x)) = T x) ↔
    ((∀ x : Fin n → Bool, H x = true → A x = T x) ∧
      (∀ x : Fin n → Bool, H x = false → (A x || B x) = T x))) ∧
  ((∀ x : Fin n → Bool, (A x || (B x && !H x)) = T x) →
    ∀ x : Fin n → Bool, A x = true → T x = true) := by
  intro n A B H T
  constructor
  · constructor
    · intro h
      exact ⟨fun x hx => by simpa [hx] using h x, fun x hx => by simpa [hx] using h x⟩
    · rintro ⟨ht, hf⟩ x
      cases hx : H x
      · simpa [hx] using hf x hx
      · simpa [hx] using ht x hx
  · intro h x hx
    simpa [hx] using (h x).symm

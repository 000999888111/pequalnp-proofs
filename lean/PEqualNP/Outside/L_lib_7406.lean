import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7406_aux

theorem frameColoring (k n : ℕ) (adj : Fin n → Fin n → Prop)
    (b : Fin k → Fin n) (c₀ : Fin k → Fin 3) :
    (∃ (cL : Fin n → Fin 3) (cR : Fin 3 → Fin 3),
      (∀ u v, adj u v → cL u ≠ cL v) ∧
      (∀ x y, x ≠ y → cR x ≠ cR y) ∧
      (∀ t x, x ≠ c₀ t → cL (b t) ≠ cR x)) ↔
    (∃ col : Fin n → Fin 3, (∀ u v, adj u v → col u ≠ col v) ∧
      (∀ t, col (b t) = c₀ t)) := by
  constructor
  · rintro ⟨cL, cR, hL, hR, hAvoid⟩
    have hInj : Function.Injective cR := by
      intro x y he
      by_contra hn
      exact hR x y hn he
    have hSurj : Function.Surjective cR := Finite.injective_iff_surjective.mp hInj
    let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective cR ⟨hInj, hSurj⟩
    have boundary (t : Fin k) : cL (b t) = σ (c₀ t) := by
      obtain ⟨x, hx⟩ := hSurj (cL (b t))
      have hAt : x = c₀ t := by
        by_contra hn
        exact hAvoid t x hn hx.symm
      change cL (b t) = cR (c₀ t)
      rw [← hAt]
      exact hx.symm
    refine ⟨fun v => σ.symm (cL v), ?_, fun t => ?_⟩
    · intro u v huv he
      exact hL u v huv (σ.symm.injective he)
    · change σ.symm (cL (b t)) = c₀ t
      rw [boundary t, σ.symm_apply_apply]
  · rintro ⟨col, hcol, hBoundary⟩
    refine ⟨col, id, hcol, fun _ _ h => h, ?_⟩
    intro t x hx h
    exact hx (h.symm.trans (hBoundary t))

end PEqualNP.Outside.L_lib_7406_aux

theorem PEqualNP.Outside.L_lib_7406 : let glue3Col : ∀ (n : ℕ), (Fin n → Fin n → Prop) → (Fin 1 → Fin n) →
    ∀ (m : ℕ), (Fin m → Fin m → Prop) → (Fin 1 → Fin m → Prop) → Prop :=
  fun n adjL b m adjR cut =>
    ∃ (cL : Fin n → Fin 3) (cR : Fin m → Fin 3),
      (∀ u v : Fin n, adjL u v → cL u ≠ cL v) ∧
      (∀ x y : Fin m, adjR x y → cR x ≠ cR y) ∧
      (∀ (t : Fin 1) (x : Fin m), cut t x → cL (b t) ≠ cR x)
∀ (n₁ n₂ : ℕ) (adj₁ : Fin n₁ → Fin n₁ → Prop) (adj₂ : Fin n₂ → Fin n₂ → Prop)
    (b₁ : Fin 1 → Fin n₁) (b₂ : Fin 1 → Fin n₂),
  let P₁ : (Fin 1 → Fin 3) → Prop := fun c =>
    ∃ col : Fin n₁ → Fin 3, (∀ u v : Fin n₁, adj₁ u v → col u ≠ col v) ∧ (∀ t : Fin 1, col (b₁ t) = c t)
  let P₂ : (Fin 1 → Fin 3) → Prop := fun c =>
    ∃ col : Fin n₂ → Fin 3, (∀ u v : Fin n₂, adj₂ u v → col u ≠ col v) ∧ (∀ t : Fin 1, col (b₂ t) = c t)
  (¬ ∀ c : Fin 1 → Fin 3, P₁ c ↔ P₂ c) →
  ∃ (adjR : Fin 3 → Fin 3 → Prop) (cut : Fin 1 → Fin 3 → Prop),
    (∀ x y : Fin 3, adjR x y → adjR y x) ∧
    (∀ x : Fin 3, ¬ adjR x x) ∧
    ¬ (glue3Col n₁ adj₁ b₁ 3 adjR cut ↔ glue3Col n₂ adj₂ b₂ 3 adjR cut) := by
  classical
  dsimp only
  intro n₁ n₂ adj₁ adj₂ b₁ b₂ h
  obtain ⟨c₀, h₀⟩ := not_forall.mp h
  refine ⟨fun x y => x ≠ y, fun t x => x ≠ c₀ t, ?_, ?_, ?_⟩
  · intro x y hxy
    exact Ne.symm hxy
  · intro x
    exact fun hx => hx rfl
  · intro agree
    have h₁ := PEqualNP.Outside.L_lib_7406_aux.frameColoring 1 n₁ adj₁ b₁ c₀
    have h₂ := PEqualNP.Outside.L_lib_7406_aux.frameColoring 1 n₂ adj₂ b₂ c₀
    exact h₀ (h₁.symm.trans (agree.trans h₂))

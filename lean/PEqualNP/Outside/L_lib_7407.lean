import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7407 : let glue3Col : ∀ (n : ℕ), (Fin n → Fin n → Prop) → (Fin 2 → Fin n) →
    ∀ (m : ℕ), (Fin m → Fin m → Prop) → (Fin 2 → Fin m → Prop) → Prop :=
  fun n adjL b m adjR cut =>
    ∃ (cL : Fin n → Fin 3) (cR : Fin m → Fin 3),
      (∀ u v : Fin n, adjL u v → cL u ≠ cL v) ∧
      (∀ x y : Fin m, adjR x y → cR x ≠ cR y) ∧
      (∀ (t : Fin 2) (x : Fin m), cut t x → cL (b t) ≠ cR x)
∀ (n₁ n₂ : ℕ) (adj₁ : Fin n₁ → Fin n₁ → Prop) (adj₂ : Fin n₂ → Fin n₂ → Prop)
    (b₁ : Fin 2 → Fin n₁) (b₂ : Fin 2 → Fin n₂),
  let P₁ : (Fin 2 → Fin 3) → Prop := fun c =>
    ∃ col : Fin n₁ → Fin 3, (∀ u v : Fin n₁, adj₁ u v → col u ≠ col v) ∧ (∀ t : Fin 2, col (b₁ t) = c t)
  let P₂ : (Fin 2 → Fin 3) → Prop := fun c =>
    ∃ col : Fin n₂ → Fin 3, (∀ u v : Fin n₂, adj₂ u v → col u ≠ col v) ∧ (∀ t : Fin 2, col (b₂ t) = c t)
  (¬ ∀ c : Fin 2 → Fin 3, P₁ c ↔ P₂ c) →
  ∃ (adjR : Fin 3 → Fin 3 → Prop) (cut : Fin 2 → Fin 3 → Prop),
    (∀ x y : Fin 3, adjR x y → adjR y x) ∧
    (∀ x : Fin 3, ¬ adjR x x) ∧
    ¬ (glue3Col n₁ adj₁ b₁ 3 adjR cut ↔ glue3Col n₂ adj₂ b₂ 3 adjR cut) := by
  classical
  dsimp only
  intro n₁ n₂ adj₁ adj₂ b₁ b₂ h
  obtain ⟨c, hc⟩ := Classical.not_forall.mp h
  refine ⟨(· ≠ ·), fun t x => x ≠ c t, fun _ _ hxy => hxy.symm, fun _ => not_not_intro rfl, ?_⟩
  have frame (n : ℕ) (adj : Fin n → Fin n → Prop) (b : Fin 2 → Fin n) :
      (∃ (left : Fin n → Fin 3) (right : Fin 3 → Fin 3),
        (∀ u v, adj u v → left u ≠ left v) ∧
        (∀ x y, x ≠ y → right x ≠ right y) ∧
        (∀ t x, x ≠ c t → left (b t) ≠ right x)) ↔
      (∃ col : Fin n → Fin 3,
        (∀ u v, adj u v → col u ≠ col v) ∧ ∀ t, col (b t) = c t) := by
    constructor
    · rintro ⟨left, right, hL, hR, hcut⟩
      have hinj : Function.Injective right := by
        intro x y heq
        by_contra hne
        exact hR x y hne heq
      let e : Fin 3 ≃ Fin 3 := Equiv.ofBijective right
        ⟨hinj, Finite.surjective_of_injective hinj⟩
      refine ⟨fun v => e.symm (left v), fun u v huv heq => hL u v huv (e.symm.injective heq), ?_⟩
      intro t
      by_contra hne
      exact hcut t (e.symm (left (b t))) hne (e.apply_symm_apply (left (b t))).symm
    · rintro ⟨col, hcol, hb⟩
      refine ⟨col, id, hcol, fun _ _ hxy => hxy, ?_⟩
      intro t x hne
      simpa only [id_eq, hb] using hne.symm
  exact fun equiv => hc ((frame n₁ adj₁ b₁).symm.trans (equiv.trans (frame n₂ adj₂ b₂)))

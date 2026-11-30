import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_3091 :
∀ n : ℕ, ∀ A : Set (Fin n × Fin n),
  let W := Bool × Fin n
  let Z := W × Bool
  let B := fun (u v : W) =>
    if u.1 = v.1 then u.2 ≤ v.2 else
    if u.1 = false then (u.2, v.2) ∈ A else (v.2, u.2) ∉ A
  let D : Set (Z × Z) := {p | (p.1.2 = p.2.2 ↔ B p.1.1 p.2.1)}
  (∀ z : Z, ∀ u : W,
    (((z,(u,true)) ∈ D) ↔ (z,(u,false)) ∉ D) ∧
    ((((u,true),z) ∈ D) ↔ ((u,false),z) ∉ D)) ∧
  ∀ Q : Set (Z × Z), Q = D ∨ Q = Dᶜ → ∀ r : ℕ,
    (∃ U V : Fin r → Set Z, ∀ x y : Z,
      (x,y) ∈ Q ↔ ∃ i, x ∈ U i ∧ y ∈ V i) ↔ 4*n ≤ r := by
  intro n A W Z B D
  constructor
  · intro z u
    rcases z with ⟨wz, ⟨_ | _⟩⟩
    · change ((false = true ↔ B wz u) ↔ ¬(false = false ↔ B wz u)) ∧
             ((true = false ↔ B u wz) ↔ ¬(false = false ↔ B u wz))
      simp
    · change ((true = true ↔ B wz u) ↔ ¬(true = false ↔ B wz u)) ∧
             ((true = true ↔ B u wz) ↔ ¬(false = true ↔ B u wz))
      simp
  · have hD_diag : ∀ z : Z, (z, z) ∈ D := by
      intro z
      simp [D, B]
    have hD_anti : ∀ z₁ z₂ : Z, (z₁, z₂) ∈ D → (z₂, z₁) ∈ D → z₁ = z₂ := by
      intro z₁ z₂ h12 h21
      rcases z₁ with ⟨⟨b₁, i₁⟩, c₁⟩
      rcases z₂ with ⟨⟨b₂, i₂⟩, c₂⟩
      simp only [D, Set.mem_ofPred_eq] at h12 h21
      have hB : B (b₁, i₁) (b₂, i₂) ↔ B (b₂, i₂) (b₁, i₁) := by
        have hc : c₁ = c₂ ↔ c₂ = c₁ := eq_comm
        exact h12.symm.trans (hc.trans h21)
      have hu : (b₁, i₁) = (b₂, i₂) := by
        cases b₁ <;> cases b₂ <;> simp only [B, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false] at hB
        · refine Prod.ext rfl ?_
          rcases le_total i₁ i₂ with h | h
          · exact le_antisymm h (hB.mp h)
          · exact le_antisymm (hB.mpr h) h
        · exact False.elim (iff_not_self hB)
        · exact False.elim (not_iff_self hB)
        · refine Prod.ext rfl ?_
          rcases le_total i₁ i₂ with h | h
          · exact le_antisymm h (hB.mp h)
          · exact le_antisymm (hB.mpr h) h
      obtain ⟨rfl, rfl⟩ := hu
      have hBB : B (b₁, i₁) (b₁, i₁) := by simp [B]
      have hc : c₁ = c₂ := h12.mpr hBB
      subst hc
      rfl
    have hcover_D : ∀ r : ℕ,
        (∃ U V : Fin r → Set Z, ∀ x y : Z, (x, y) ∈ D ↔ ∃ i, x ∈ U i ∧ y ∈ V i) ↔ 4 * n ≤ r := by
      intro r
      have hcard : Fintype.card Z = 4 * n := by
        simp [Z, W]
        ring
      constructor
      · rintro ⟨U, V, hUV⟩
        have hmem : ∀ z : Z, ∃ i : Fin r, z ∈ U i ∧ z ∈ V i := fun z => (hUV z z).mp (hD_diag z)
        choose f hf using hmem
        have hinj : Function.Injective f := by
          intro z₁ z₂ hfz
          have h12 : (z₁, z₂) ∈ D := (hUV z₁ z₂).mpr ⟨f z₁, (hf z₁).1, hfz ▸ (hf z₂).2⟩
          have h21 : (z₂, z₁) ∈ D := (hUV z₂ z₁).mpr ⟨f z₂, (hf z₂).1, hfz.symm ▸ (hf z₁).2⟩
          exact hD_anti z₁ z₂ h12 h21
        have hle := Fintype.card_le_of_injective f hinj
        simpa [hcard] using hle
      · intro hr
        let e : Z ≃ Fin (4 * n) := Fintype.equivFinOfCardEq hcard
        let g : Z → Fin r := fun z => Fin.castLE hr (e z)
        refine ⟨fun i => {x | g x = i}, fun i => {y | ∃ x, g x = i ∧ (x, y) ∈ D}, ?_⟩
        intro x y
        constructor
        · intro hxy
          exact ⟨g x, rfl, x, rfl, hxy⟩
        · rintro ⟨i, rfl, x', hx', hxy⟩
          have hx : x' = x := e.injective (Fin.castLE_injective hr hx')
          simpa [hx] using hxy
    intro Q hQ r
    rcases hQ with rfl | rfl
    · exact hcover_D r
    · let flip : Z → Z := fun z => (z.1, !z.2)
      have hflip : ∀ x y : Z, (x, y) ∈ Dᶜ ↔ (x, flip y) ∈ D := by
        intro x y
        rcases x with ⟨ux, ⟨_ | _⟩⟩ <;> rcases y with ⟨uy, ⟨_ | _⟩⟩ <;> simp [D, flip]
      have hflip2 : ∀ x y : Z, (x, y) ∈ D ↔ (x, flip y) ∈ Dᶜ := by
        intro x y
        rcases x with ⟨ux, ⟨_ | _⟩⟩ <;> rcases y with ⟨uy, ⟨_ | _⟩⟩ <;> simp [D, flip]
      refine Iff.trans ⟨?_, ?_⟩ (hcover_D r)
      · rintro ⟨U, V, hUV⟩
        refine ⟨U, fun i => flip ⁻¹' V i, ?_⟩
        intro x y
        exact (hflip2 x y).trans (hUV x (flip y))
      · rintro ⟨U, V, hUV⟩
        refine ⟨U, fun i => flip ⁻¹' V i, ?_⟩
        intro x y
        exact (hflip x y).trans (hUV x (flip y))

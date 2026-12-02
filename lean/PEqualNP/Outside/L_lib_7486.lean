import PEqualNP.Defs

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_7486 :
∀ (m w : ℕ) (F : Finset (Fin m × Bool) → Prop) (P : Finset (Fin m × Bool)),
  (∀ x : Fin m, ¬((x, true) ∈ P ∧ (x, false) ∈ P)) →
  let Clause : Type := Finset (Fin m × Bool)
  let ResClosed : ℕ → (Clause → Prop) → (Clause → Prop) → Prop :=
    fun k A R =>
      (∀ C : Clause, A C → C.card ≤ k → R C) ∧
      (∀ C D : Clause, R C → C ⊆ D → D.card ≤ k → R D) ∧
      (∀ (C₁ C₂ : Clause) (x : Fin m),
        R C₁ → R C₂ → (x, true) ∈ C₁ → (x, false) ∈ C₂ →
        ((C₁.erase (x, true)) ∪ (C₂.erase (x, false))).card ≤ k →
        R ((C₁.erase (x, true)) ∪ (C₂.erase (x, false))))
  let F_P : Clause → Prop := fun C => F C ∨ ∃ l ∈ P, C = ({(l.1, !l.2)} : Clause)
  (∀ R : Clause → Prop, ResClosed w F_P R → R (∅ : Clause)) →
  (∀ R : Clause → Prop, ResClosed (w + P.card) F R → R P) := by
  intro m w F P hP
  classical
  dsimp only
  intro hrefute R hR
  rcases hR with ⟨haxiom, hweak, hres⟩
  let neg : Fin m × Bool → Fin m × Bool := fun l => (l.1, !l.2)
  let S : Finset (Fin m × Bool) → Prop :=
    fun C => (∃ l ∈ P, neg l ∈ C) ∨ R (C ∪ P)
  have hsize (C : Finset (Fin m × Bool)) (hc : C.card ≤ w) :
      (C ∪ P).card ≤ w + P.card :=
    (Finset.card_union_le C P).trans (Nat.add_le_add_right hc P.card)
  have hs : S ∅ := by
    apply hrefute S
    refine ⟨?_, ?_, ?_⟩
    · intro C hA hc
      change (∃ l ∈ P, neg l ∈ C) ∨ R (C ∪ P)
      rcases hA with hF | ⟨l, hl, hC⟩
      · right
        exact hweak C (C ∪ P) (haxiom C hF (by omega))
          Finset.subset_union_left (hsize C hc)
      · left
        refine ⟨l, hl, ?_⟩
        rw [hC]
        simp [neg]
    · intro C D hC hCD hd
      change (∃ l ∈ P, neg l ∈ C) ∨ R (C ∪ P) at hC
      change (∃ l ∈ P, neg l ∈ D) ∨ R (D ∪ P)
      rcases hC with ⟨l, hl, hmem⟩ | hRC
      · exact Or.inl ⟨l, hl, hCD hmem⟩
      · right
        apply hweak (C ∪ P) (D ∪ P) hRC _ (hsize D hd)
        intro l hl
        rcases Finset.mem_union.mp hl with h | h
        · exact Finset.mem_union_left _ (hCD h)
        · exact Finset.mem_union_right _ h
    · intro C₁ C₂ x h₁ h₂ hp hn hc
      change (∃ l ∈ P, neg l ∈ C₁) ∨ R (C₁ ∪ P) at h₁
      change (∃ l ∈ P, neg l ∈ C₂) ∨ R (C₂ ∪ P) at h₂
      let D := C₁.erase (x, true) ∪ C₂.erase (x, false)
      change (∃ l ∈ P, neg l ∈ D) ∨ R (D ∪ P)
      have hd : D.card ≤ w := hc
      by_cases hspecial : ∃ l ∈ P, neg l ∈ D
      · exact Or.inl hspecial
      right
      have hleft : R (C₁ ∪ P) ∨ (x, false) ∈ P := by
        rcases h₁ with ⟨l, hl, hmem⟩ | hRC
        · right
          have heq : neg l = (x, true) := by
            by_contra hne
            apply hspecial
            refine ⟨l, hl, ?_⟩
            exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, hmem⟩)
          have hlit : l = (x, false) := by
            simpa [neg] using congrArg neg heq
          simpa [hlit] using hl
        · exact Or.inl hRC
      have hright : R (C₂ ∪ P) ∨ (x, true) ∈ P := by
        rcases h₂ with ⟨l, hl, hmem⟩ | hRC
        · right
          have heq : neg l = (x, false) := by
            by_contra hne
            apply hspecial
            refine ⟨l, hl, ?_⟩
            exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne, hmem⟩)
          have hlit : l = (x, true) := by
            simpa [neg] using congrArg neg heq
          simpa [hlit] using hl
        · exact Or.inl hRC
      rcases hleft with hRC₁ | hnegative
      · rcases hright with hRC₂ | hpositive
        · have heq : (C₁ ∪ P).erase (x, true) ∪ (C₂ ∪ P).erase (x, false) =
              D ∪ P := by
            ext l
            simp only [D, Finset.mem_union, Finset.mem_erase]
            have hpn : (x, true) ≠ (x, false) := by simp
            constructor
            · rintro (⟨h, hC | hP'⟩ | ⟨h, hC | hP'⟩)
              · exact Or.inl (Or.inl ⟨h, hC⟩)
              · exact Or.inr hP'
              · exact Or.inl (Or.inr ⟨h, hC⟩)
              · exact Or.inr hP'
            · rintro ((hC | hC) | hP')
              · exact Or.inl ⟨hC.1, Or.inl hC.2⟩
              · exact Or.inr ⟨hC.1, Or.inl hC.2⟩
              · by_cases hp' : l = (x, true)
                · exact Or.inr ⟨fun hn' => hpn (hp'.symm.trans hn'), Or.inr hP'⟩
                · exact Or.inl ⟨hp', Or.inr hP'⟩
          have hcard : ((C₁ ∪ P).erase (x, true) ∪
              (C₂ ∪ P).erase (x, false)).card ≤ w + P.card := by
            rw [heq]
            exact hsize D hd
          have hresult := hres (C₁ ∪ P) (C₂ ∪ P) x hRC₁ hRC₂
            (Finset.mem_union_left _ hp) (Finset.mem_union_left _ hn) hcard
          simpa only [heq] using hresult
        · apply hweak (C₁ ∪ P) (D ∪ P) hRC₁ _ (hsize D hd)
          intro l hl
          rcases Finset.mem_union.mp hl with h | h
          · by_cases heq : l = (x, true)
            · subst l
              exact Finset.mem_union_right _ hpositive
            · exact Finset.mem_union_left _
                (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨heq, h⟩))
          · exact Finset.mem_union_right _ h
      · rcases hright with hRC₂ | hpositive
        · apply hweak (C₂ ∪ P) (D ∪ P) hRC₂ _ (hsize D hd)
          intro l hl
          rcases Finset.mem_union.mp hl with h | h
          · by_cases heq : l = (x, false)
            · subst l
              exact Finset.mem_union_right _ hnegative
            · exact Finset.mem_union_left _
                (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨heq, h⟩))
          · exact Finset.mem_union_right _ h
        · exact (hP x ⟨hpositive, hnegative⟩).elim
  change (∃ l ∈ P, neg l ∈ (∅ : Finset (Fin m × Bool))) ∨ R (∅ ∪ P) at hs
  rcases hs with ⟨l, hl, hbad⟩ | hresult
  · simp at hbad
  · simpa using hresult


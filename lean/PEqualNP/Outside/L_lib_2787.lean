import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_2787 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ k p q : ℕ, let V := Fin p
  ∀ (F : (V → ℤ) → Prop) (g : V → Bool) (u v : Fin q → V) (tag : Fin q → Fin k),
    (∀ h, F h → ∀ e, |h (v e) - h (u e)| ≤ 1) →
    (∀ h h', F h → F h' → ∀ i j, g i = g j →
      (h j - h i) % 2 = (h' j - h' i) % 2) →
    let yes := fun X : Finset (Fin k) =>
      ∃ h, F h ∧ ∀ e, h (u e) = h (v e) → tag e ∈ X
    (∃ (live : Bool) (C P Q : Finset (Fin k)),
      Disjoint C P ∧ Disjoint C Q ∧ Disjoint P Q ∧
      ∀ X, yes X ↔ live = true ∧ C ⊆ X ∧ (P ⊆ X ∨ Q ⊆ X)) ∧
      ∀ A : Finset (Fin k),
        (A.powerset.image (fun X => Aᶜ.powerset.filter (fun Y => yes (X ∪ Y)))).card ≤ 4) := by
  intro k p q V F g u v tag hstep hpar yes
  have key : ∃ (live : Bool) (R1 R2 : Finset (Fin k)),
      ∀ X, yes X ↔ live = true ∧ (R1 ⊆ X ∨ R2 ⊆ X) := by
    classical
    let R : (V → ℤ) → Finset (Fin k) := fun h =>
      (Finset.univ.filter (fun e => h (u e) = h (v e))).image tag
    have hR : ∀ h X, (∀ e, h (u e) = h (v e) → tag e ∈ X) ↔ R h ⊆ X := by
      intro h X
      simp only [R, Finset.image_subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    have hyes : ∀ X, yes X ↔ ∃ h, F h ∧ R h ⊆ X := by
      intro X
      exact exists_congr (fun h => and_congr_right (fun _ => hR h X))
    have same : ∀ h h', F h → F h' → (∀ i j, (h i - h' i) % 2 = (h j - h' j) % 2) →
        R h = R h' := by
      intro h h' hh hh' hd
      have this : ∀ e, (h (u e) = h (v e) ↔ h' (u e) = h' (v e)) := by
        intro e
        have h1 := abs_le.mp (hstep h hh e)
        have h2 := abs_le.mp (hstep h' hh' e)
        have h3 := hd (u e) (v e)
        omega
      show Finset.image tag _ = Finset.image tag _
      congr 1
      exact Finset.filter_congr (fun e _ => this e)
    have grp : ∀ h h', F h → F h' → ∀ i j, g i = g j →
        (h i - h' i) % 2 = (h j - h' j) % 2 := by
      intro h h' hh hh' i j hij
      have := hpar h h' hh hh' i j hij
      omega
    by_cases hF : ∃ h, F h
    · obtain ⟨h0, h0F⟩ := hF
      by_cases hall : ∀ h, F h → R h = R h0
      · refine ⟨true, R h0, R h0, fun X => ?_⟩
        rw [hyes]
        constructor
        · rintro ⟨h, hh, hs⟩
          rw [hall h hh] at hs
          exact ⟨rfl, Or.inl hs⟩
        · rintro ⟨-, hs | hs⟩ <;> exact ⟨h0, h0F, hs⟩
      · obtain ⟨h1, hh1⟩ := not_forall.mp hall
        obtain ⟨h1F, hne⟩ := Classical.not_imp.mp hh1
        have two : ∀ h, F h → R h = R h0 ∨ R h = R h1 := by
          intro h hh
          have this : ¬ ∀ i j, (h1 i - h0 i) % 2 = (h1 j - h0 j) % 2 :=
            fun hd => hne (same h1 h0 h1F h0F hd)
          obtain ⟨i, hi⟩ := not_forall.mp this
          obtain ⟨j, hij⟩ := not_forall.mp hi
          have gij : g i ≠ g j := fun e => hij (grp h1 h0 h1F h0F i j e)
          have cover : ∀ l, g l = g i ∨ g l = g j := by
            intro l
            revert gij
            cases g l <;> cases g i <;> cases g j <;> simp
          have lift : ∀ h', F h' → (h i - h' i) % 2 = (h j - h' j) % 2 → R h = R h' := by
            intro h' h'F e
            apply same h h' hh h'F
            have all : ∀ l, (h l - h' l) % 2 = (h i - h' i) % 2 := by
              intro l
              rcases cover l with c | c
              · exact grp h h' hh h'F l i c
              · exact (grp h h' hh h'F l j c).trans e.symm
            intro a b
            rw [all a, all b]
          by_cases c : (h i - h0 i) % 2 = (h j - h0 j) % 2
          · exact Or.inl (lift h0 h0F c)
          · refine Or.inr (lift h1 h1F ?_)
            omega
        refine ⟨true, R h0, R h1, fun X => ?_⟩
        rw [hyes]
        constructor
        · rintro ⟨h, hh, hs⟩
          rcases two h hh with e | e <;> rw [e] at hs
          · exact ⟨rfl, Or.inl hs⟩
          · exact ⟨rfl, Or.inr hs⟩
        · rintro ⟨-, hs | hs⟩
          · exact ⟨h0, h0F, hs⟩
          · exact ⟨h1, h1F, hs⟩
    · refine ⟨false, ∅, ∅, fun X => ?_⟩
      rw [hyes]
      constructor
      · rintro ⟨h, hh, -⟩
        exact absurd ⟨h, hh⟩ hF
      · rintro ⟨h, -⟩
        exact Bool.noConfusion h
  obtain ⟨live, R1, R2, hk⟩ := key
  constructor
  · refine ⟨live, R1 ∩ R2, R1 \ R2, R2 \ R1, ?_, ?_, ?_, fun X => ?_⟩
    iterate 3
      rw [Finset.disjoint_left]
      intro a h1 h2
      simp only [Finset.mem_inter, Finset.mem_sdiff] at h1 h2
      tauto
    rw [hk]
    refine and_congr_right (fun _ => ?_)
    constructor
    · rintro (h | h)
      · exact ⟨fun a ha => h (Finset.mem_inter.mp ha).1,
          Or.inl (fun a ha => h (Finset.mem_sdiff.mp ha).1)⟩
      · exact ⟨fun a ha => h (Finset.mem_inter.mp ha).2,
          Or.inr (fun a ha => h (Finset.mem_sdiff.mp ha).1)⟩
    · rintro ⟨hC, hP | hQ⟩
      · refine Or.inl (fun a ha => ?_)
        by_cases c : a ∈ R2
        · exact hC (Finset.mem_inter.mpr ⟨ha, c⟩)
        · exact hP (Finset.mem_sdiff.mpr ⟨ha, c⟩)
      · refine Or.inr (fun a ha => ?_)
        by_cases c : a ∈ R1
        · exact hC (Finset.mem_inter.mpr ⟨c, ha⟩)
        · exact hQ (Finset.mem_sdiff.mpr ⟨ha, c⟩)
  · intro A
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    let f : Bool × Bool → Finset (Finset (Fin k)) := fun b =>
      Aᶜ.powerset.filter (fun Y => live = true ∧
        ((b.1 = true ∧ R1 \ A ⊆ Y) ∨ (b.2 = true ∧ R2 \ A ⊆ Y)))
    refine le_trans (Finset.card_le_card (t := Finset.univ.image f) ?_)
      (le_trans Finset.card_image_le (by simp))
    intro S hS
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hS
    rw [Finset.mem_powerset] at hX
    refine Finset.mem_image.mpr
      ⟨(decide (R1 ∩ A ⊆ X), decide (R2 ∩ A ⊆ X)), Finset.mem_univ _, ?_⟩
    dsimp only [f]
    apply Finset.filter_congr
    intro Y hY
    rw [Finset.mem_powerset] at hY
    have split : ∀ R : Finset (Fin k), R ⊆ X ∪ Y ↔ R ∩ A ⊆ X ∧ R \ A ⊆ Y := by
      intro R
      constructor
      · intro h
        refine ⟨fun a ha => ?_, fun a ha => ?_⟩
        · rw [Finset.mem_inter] at ha
          rcases Finset.mem_union.mp (h ha.1) with c | c
          · exact c
          · exact absurd ha.2 (Finset.mem_compl.mp (hY c))
        · rw [Finset.mem_sdiff] at ha
          rcases Finset.mem_union.mp (h ha.1) with c | c
          · exact absurd (hX c) ha.2
          · exact c
      · rintro ⟨h1, h2⟩ a ha
        by_cases c : a ∈ A
        · exact Finset.mem_union_left _ (h1 (Finset.mem_inter.mpr ⟨ha, c⟩))
        · exact Finset.mem_union_right _ (h2 (Finset.mem_sdiff.mpr ⟨ha, c⟩))
    rw [hk, split, split]
    simp only [decide_eq_true_eq]

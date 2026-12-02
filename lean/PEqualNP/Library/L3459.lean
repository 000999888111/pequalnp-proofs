import Mathlib

/-! L-lib-3459: heavy point. If a nonempty set U meets every nonempty member of a family F,
some point of U lies in at least a 1/|U| share of the nonempty members of F. -/

theorem PEqualNP.Library.L3459 : ∀ {α : Type} [DecidableEq α] (U : Finset α) (F : Finset (Finset α)),
  U.Nonempty → (∀ A ∈ F, A.Nonempty → (A ∩ U).Nonempty) →
  ∃ a ∈ U, (F.filter (fun A => A.Nonempty)).card ≤ U.card * (F.filter (fun A => a ∈ A)).card := by
  intro α _ U F hU h
  obtain ⟨a, haU, hmax⟩ :=
    Finset.exists_max_image U (fun a => (F.filter (fun A => a ∈ A)).card) hU
  refine ⟨a, haU, ?_⟩
  have hsub : F.filter (fun A => A.Nonempty) ⊆ U.biUnion (fun b => F.filter (fun A => b ∈ A)) := by
    intro A hA
    rw [Finset.mem_filter] at hA
    obtain ⟨b, hb⟩ := h A hA.1 hA.2
    rw [Finset.mem_inter] at hb
    rw [Finset.mem_biUnion]
    exact ⟨b, hb.2, Finset.mem_filter.mpr ⟨hA.1, hb.1⟩⟩
  calc (F.filter (fun A => A.Nonempty)).card
      ≤ (U.biUnion (fun b => F.filter (fun A => b ∈ A))).card := Finset.card_le_card hsub
    _ ≤ ∑ b ∈ U, (F.filter (fun A => b ∈ A)).card := Finset.card_biUnion_le
    _ ≤ U.card • (F.filter (fun A => a ∈ A)).card := Finset.sum_le_card_nsmul _ _ _ hmax
    _ = U.card * (F.filter (fun A => a ∈ A)).card := smul_eq_mul _ _

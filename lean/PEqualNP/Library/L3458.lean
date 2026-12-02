import Mathlib

/-! L-lib-3458: a family of finite sets each of size at most ℓ has p pairwise
disjoint members or a set of at most (p-1)ℓ points meeting every nonempty member.
Proof: a pairwise disjoint subfamily of nonempty members of maximum size. -/

theorem PEqualNP.Library.L3458 : ∀ {α : Type} [DecidableEq α] (ℓ p : ℕ) (F : Finset (Finset α)),
  (∀ A ∈ F, A.card ≤ ℓ) →
  (∃ G ⊆ F, G.card = p ∧ ∀ A ∈ G, ∀ B ∈ G, A ≠ B → Disjoint A B) ∨
  (∃ U : Finset α, U.card ≤ (p - 1) * ℓ ∧ ∀ A ∈ F, A.Nonempty → (A ∩ U).Nonempty) := by
  intro α _ ℓ p F h
  classical
  obtain ⟨G, hG, hmax⟩ := Finset.exists_max_image
    (F.powerset.filter (fun G : Finset (Finset α) =>
      (∀ A ∈ G, A.Nonempty) ∧ ∀ A ∈ G, ∀ B ∈ G, A ≠ B → Disjoint A B))
    Finset.card ⟨∅, by simp⟩
  obtain ⟨hGF, hne, hdisj⟩ := Finset.mem_filter.mp hG
  rw [Finset.mem_powerset] at hGF
  by_cases hp : p ≤ G.card
  · left
    obtain ⟨G', hG'G, hcard⟩ := Finset.exists_subset_card_eq hp
    exact ⟨G', hG'G.trans hGF, hcard,
      fun A hA B hB hAB => hdisj A (hG'G hA) B (hG'G hB) hAB⟩
  · right
    refine ⟨G.biUnion id, ?_, ?_⟩
    · calc (G.biUnion id).card ≤ ∑ A ∈ G, (id A).card := Finset.card_biUnion_le
        _ ≤ ∑ _A ∈ G, ℓ := Finset.sum_le_sum (fun A hA => h A (hGF hA))
        _ = G.card * ℓ := by simp
        _ ≤ (p - 1) * ℓ := Nat.mul_le_mul_right ℓ (by omega)
    · intro A hA hAne
      by_contra hcon
      rw [Finset.not_nonempty_iff_eq_empty] at hcon
      have hAU : Disjoint A (G.biUnion id) := Finset.disjoint_iff_inter_eq_empty.mpr hcon
      have hAG : A ∉ G := by
        intro hAG
        obtain ⟨x, hx⟩ := hAne
        exact Finset.disjoint_left.mp hAU hx (Finset.mem_biUnion.mpr ⟨A, hAG, hx⟩)
      have hdA : ∀ B ∈ G, Disjoint A B := fun B hB =>
        hAU.mono_right (Finset.subset_biUnion_of_mem id hB)
      have hins : insert A G ∈ F.powerset.filter (fun G : Finset (Finset α) =>
          (∀ A ∈ G, A.Nonempty) ∧ ∀ A ∈ G, ∀ B ∈ G, A ≠ B → Disjoint A B) := by
        refine Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.insert_subset hA hGF), ?_, ?_⟩
        · intro B hB
          rcases Finset.mem_insert.mp hB with hBA | hB
          · rw [hBA]; exact hAne
          · exact hne B hB
        · intro B hB C hC hBC
          rcases Finset.mem_insert.mp hB with hBA | hB <;>
            rcases Finset.mem_insert.mp hC with hCA | hC
          · exact absurd (hBA.trans hCA.symm) hBC
          · rw [hBA]; exact hdA C hC
          · rw [hCA]; exact (hdA B hB).symm
          · exact hdisj B hB C hC hBC
      have hle := hmax _ hins
      have hc : (insert A G).card = G.card + 1 := by simp [hAG]
      omega

import Mathlib

/-!
L-lib-3466: if `W` has more than `ℓ` points and `ℓ < k ≤ n`, at most `C(n-ℓ-1, k-ℓ-1)` of the
`k`-element sets of `n` points contain `W`. A known counting fact, rebuilt in house.
-/

namespace PEqualNP.Library.Floor3466

/-- `C(m, j) ≤ C(m + d, j + d)`. -/
theorem choose_le_choose_add (d m j : ℕ) : m.choose j ≤ (m + d).choose (j + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h : (m + d + 1).choose (j + d + 1) =
        (m + d).choose (j + d) + (m + d).choose (j + d + 1) := Nat.choose_succ_succ _ _
    have e1 : m + (d + 1) = m + d + 1 := rfl
    have e2 : j + (d + 1) = j + d + 1 := rfl
    rw [e1, e2, h]
    omega

/-- The `k`-sets containing `W` number at most `C(n - |W|, k - |W|)`. -/
theorem card_supersets_le (n k : ℕ) (W : Finset (Fin n)) :
    (Finset.univ.filter (fun K : Finset (Fin n) => K.card = k ∧ W ⊆ K)).card ≤
      (n - W.card).choose (k - W.card) := by
  classical
  have hinj : Set.InjOn (fun K : Finset (Fin n) => K \ W)
      (↑(Finset.univ.filter (fun K : Finset (Fin n) => K.card = k ∧ W ⊆ K)) :
        Set (Finset (Fin n))) := by
    intro K hK K' hK' h
    have hK2 : W ⊆ K := (Finset.mem_filter.1 (Finset.mem_coe.1 hK)).2.2
    have hK'2 : W ⊆ K' := (Finset.mem_filter.1 (Finset.mem_coe.1 hK')).2.2
    have h' : K \ W = K' \ W := h
    rw [← Finset.sdiff_union_of_subset hK2, ← Finset.sdiff_union_of_subset hK'2, h']
  have hsub : (Finset.univ.filter (fun K : Finset (Fin n) => K.card = k ∧ W ⊆ K)).image
      (fun K : Finset (Fin n) => K \ W) ⊆ Finset.powersetCard (k - W.card) Wᶜ := by
    intro S hS
    obtain ⟨K, hK, rfl⟩ := Finset.mem_image.1 hS
    obtain ⟨hKc, hKW⟩ := (Finset.mem_filter.1 hK).2
    refine Finset.mem_powersetCard.2 ⟨?_, ?_⟩
    · intro x hx
      exact Finset.mem_compl.2 (Finset.mem_sdiff.1 hx).2
    · have := Finset.card_sdiff_add_card_eq_card hKW
      omega
  calc (Finset.univ.filter (fun K : Finset (Fin n) => K.card = k ∧ W ⊆ K)).card
      = ((Finset.univ.filter (fun K : Finset (Fin n) => K.card = k ∧ W ⊆ K)).image
          (fun K : Finset (Fin n) => K \ W)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.powersetCard (k - W.card) Wᶜ).card := Finset.card_le_card hsub
    _ = (n - W.card).choose (k - W.card) := by
        rw [Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin]

end PEqualNP.Library.Floor3466

theorem PEqualNP.Library.L3466 : ∀ (n k ℓ : ℕ) (W : Finset (Fin n)), ℓ + 1 ≤ W.card → ℓ < k → k ≤ n →
  (Finset.univ.filter (fun K : Finset (Fin n) => K.card = k ∧ W ⊆ K)).card ≤
    (n - ℓ - 1).choose (k - ℓ - 1) := by
  intro n k ℓ W hW hlk hkn
  by_cases hw : W.card ≤ k
  · refine le_trans (PEqualNP.Library.Floor3466.card_supersets_le n k W) ?_
    have h := PEqualNP.Library.Floor3466.choose_le_choose_add
      (W.card - (ℓ + 1)) (n - W.card) (k - W.card)
    have e1 : n - W.card + (W.card - (ℓ + 1)) = n - ℓ - 1 := by omega
    have e2 : k - W.card + (W.card - (ℓ + 1)) = k - ℓ - 1 := by omega
    rw [e1, e2] at h
    exact h
  · have h0 : (Finset.univ.filter (fun K : Finset (Fin n) => K.card = k ∧ W ⊆ K)) = ∅ := by
      apply Finset.filter_eq_empty_iff.2
      intro K _ hK
      exact hw (hK.1 ▸ Finset.card_le_card hK.2)
    rw [h0]
    simp

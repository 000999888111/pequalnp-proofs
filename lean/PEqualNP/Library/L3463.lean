import Mathlib
import PEqualNP.Library.L3462

/-!
Row L-lib-3463 (one set is rainbow half the time): with l(l-1) <= k-1 and |Z| <= l, at most half
of the colourings of n points by k-1 colours fail to be injective on Z. Union bound over the
unordered pairs of Z, each pair counted by L-lib-3462.
-/

namespace PEqualNP.Library.Floor3463

/-- The colourings that agree on the two points of the pair `p`. -/
def S {n : ℕ} (c : ℕ) (p : Fin n × Fin n) : Finset (Fin n → Fin c) :=
  Finset.univ.filter (fun f => f p.1 = f p.2)

end PEqualNP.Library.Floor3463

theorem PEqualNP.Library.L3463 : ∀ (n k ℓ : ℕ) (Z : Finset (Fin n)), 2 ≤ k → ℓ * (ℓ - 1) ≤ k - 1 → Z.card ≤ ℓ →
  2 * (Finset.univ.filter (fun f : Fin n → Fin (k - 1) =>
    ¬ ∀ a ∈ Z, ∀ b ∈ Z, f a = f b → a = b)).card ≤ (k - 1) ^ n := by
  intro n k ℓ Z hk hℓ hZ
  set c := k - 1 with hc
  have hc1 : 1 ≤ c := by omega
  set B := Finset.univ.filter (fun f : Fin n → Fin c =>
    ¬ ∀ a ∈ Z, ∀ b ∈ Z, f a = f b → a = b) with hB
  set P := Z.offDiag.filter (fun p : Fin n × Fin n => p.1 < p.2) with hPdef
  have hsub : B ⊆ P.biUnion (PEqualNP.Library.Floor3463.S c) := by
    intro f hf
    simp only [hB, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hf
    obtain ⟨a, ha, b, hb, hfab, hne⟩ := hf
    rw [Finset.mem_biUnion]
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨(a, b), by simp [hPdef, Finset.mem_offDiag, ha, hb, hne, h],
        by simp [PEqualNP.Library.Floor3463.S, hfab]⟩
    · exact ⟨(b, a), by simp [hPdef, Finset.mem_offDiag, ha, hb, Ne.symm hne, h],
        by simp [PEqualNP.Library.Floor3463.S, hfab]⟩
  have hS : ∀ p ∈ P, c * (PEqualNP.Library.Floor3463.S c p).card = c ^ n := by
    intro p hp
    simp only [hPdef, Finset.mem_filter, Finset.mem_offDiag] at hp
    exact PEqualNP.Library.L3462 n c p.1 p.2 (ne_of_lt hp.2)
  have hbad : c * B.card ≤ P.card * c ^ n := by
    calc c * B.card ≤ c * (P.biUnion (PEqualNP.Library.Floor3463.S c)).card :=
          Nat.mul_le_mul_left _ (Finset.card_le_card hsub)
      _ ≤ c * ∑ p ∈ P, (PEqualNP.Library.Floor3463.S c p).card :=
          Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ = ∑ p ∈ P, c * (PEqualNP.Library.Floor3463.S c p).card := Finset.mul_sum _ _ _
      _ = ∑ p ∈ P, c ^ n := Finset.sum_congr rfl hS
      _ = P.card * c ^ n := by rw [Finset.sum_const, smul_eq_mul]
  have hP : 2 * P.card ≤ c := by
    have h1 : P.card + (Z.offDiag.filter (fun p : Fin n × Fin n => ¬ p.1 < p.2)).card
        = Z.offDiag.card := by
      first
        | exact Finset.card_filter_add_card_filter_not _
        | exact Finset.filter_card_add_filter_neg_card_eq_card _
        | (rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_neg _ _ _),
            Finset.filter_union_filter_neg_eq])
        | (rw [← Finset.card_union_eq_card_add_card.mpr (Finset.disjoint_filter_filter_neg _ _ _),
            Finset.filter_union_filter_neg_eq])
    have h2 : P.card ≤ (Z.offDiag.filter (fun p : Fin n × Fin n => ¬ p.1 < p.2)).card := by
      apply Finset.card_le_card_of_injOn Prod.swap
      · intro p hp
        simp only [hPdef, Finset.coe_filter, Finset.mem_coe, Finset.mem_filter,
          Finset.mem_offDiag, Set.mem_setOf_eq] at hp ⊢
        obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hp
        exact ⟨⟨h2, h1, Ne.symm h3⟩, by simp only [Prod.fst_swap, Prod.snd_swap]; omega⟩
      · intro p _ q _ h
        exact Prod.swap_injective h
    have h3 := Finset.offDiag_card Z
    have h4 : Z.card * Z.card - Z.card ≤ ℓ * (ℓ - 1) := by
      rw [← Nat.mul_sub_one]
      exact Nat.mul_le_mul hZ (Nat.sub_le_sub_right hZ 1)
    omega
  have hfin : c * (2 * B.card) ≤ c * c ^ n := by
    calc c * (2 * B.card) = 2 * (c * B.card) := by ring
      _ ≤ 2 * (P.card * c ^ n) := Nat.mul_le_mul_left _ hbad
      _ = (2 * P.card) * c ^ n := by ring
      _ ≤ c * c ^ n := Nat.mul_le_mul_right _ hP
  exact Nat.le_of_mul_le_mul_left hfin (by omega)

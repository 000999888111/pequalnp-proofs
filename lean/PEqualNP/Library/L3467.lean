import Mathlib
import PEqualNP.Library.L3461
import PEqualNP.Library.L3465
import PEqualNP.Library.L3466

/-! L-lib-3467: the AND step of the approximation method (a known result rebuilt; conjecture until checked).
Proof: let U be the unions X ∪ X' (X ∈ A, X' ∈ B), at most m·m of them, and A' the pluck closure (L3461) of
the unions of size at most ℓ. A missed k-set contains a union of size more than ℓ (else a set of A' sits in
it), so it is one of the at most C(n-ℓ-1, k-ℓ-1) k-supersets (L3466) of one of at most m·m unions. A false
accept is, by the transfer clause, rainbow on a plucked core but on no petal (rainbow on a union would be
rainbow on both parts), and R08 (L3465) bounds each such set; there are at most m·m plucks. -/

namespace PEqualNP.Library.Floor3467

theorem r08 :
∀ (n k ℓ p : ℕ) (Y : Finset (Fin n)) (P : Finset (Finset (Fin n))),
  2 ≤ k → ℓ * (ℓ - 1) ≤ k - 1 → 2 ≤ p → P.card = p → (∀ Z ∈ P, Z.card ≤ ℓ) →
  (∀ Z₁ ∈ P, ∀ Z₂ ∈ P, Z₁ ≠ Z₂ → Z₁ ∩ Z₂ = Y) →
  (Finset.univ.filter (fun f : Fin n → Fin (k - 1) =>
    (∀ a ∈ Y, ∀ b ∈ Y, f a = f b → a = b) ∧
    ∀ Z ∈ P, ¬ ∀ a ∈ Z, ∀ b ∈ Z, f a = f b → a = b)).card * 2 ^ p ≤ (k - 1) ^ n
 := PEqualNP.Library.L3465

theorem card_biUnion_le_mul {β γ : Type} [DecidableEq γ] (s : Finset β) (t : β → Finset γ) (c : ℕ)
    (h : ∀ x ∈ s, (t x).card ≤ c) : (s.biUnion t).card ≤ s.card * c := by
  calc (s.biUnion t).card ≤ ∑ x ∈ s, (t x).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ s, c := Finset.sum_le_sum h
    _ = s.card * c := by rw [Finset.sum_const, smul_eq_mul]

end PEqualNP.Library.Floor3467

theorem PEqualNP.Library.L3467 :
∀ (n k ℓ p : ℕ) (A B : Finset (Finset (Fin n))),
  2 ≤ k → 2 ≤ ℓ → ℓ * (ℓ - 1) ≤ k - 1 → ℓ < k → k ≤ n → 2 ≤ p →
  A.card ≤ ℓ.factorial * (p - 1) ^ ℓ → B.card ≤ ℓ.factorial * (p - 1) ^ ℓ →
  (∀ Z ∈ A, Z.card ≤ ℓ) → (∀ Z ∈ B, Z.card ≤ ℓ) →
  ∃ A' : Finset (Finset (Fin n)), A'.card ≤ ℓ.factorial * (p - 1) ^ ℓ ∧ (∀ Z ∈ A', Z.card ≤ ℓ) ∧
    (Finset.univ.filter (fun K : Finset (Fin n) => K.card = k ∧ (∃ Z ∈ A, Z ⊆ K) ∧ (∃ Z ∈ B, Z ⊆ K) ∧
      ¬ ∃ Z ∈ A', Z ⊆ K)).card ≤
      (ℓ.factorial * (p - 1) ^ ℓ) * (ℓ.factorial * (p - 1) ^ ℓ) * (n - ℓ - 1).choose (k - ℓ - 1) ∧
    (Finset.univ.filter (fun f : Fin n → Fin (k - 1) =>
      (∃ Z ∈ A', ∀ a ∈ Z, ∀ b ∈ Z, f a = f b → a = b) ∧
      ¬ ((∃ Z ∈ A, ∀ a ∈ Z, ∀ b ∈ Z, f a = f b → a = b) ∧ (∃ Z ∈ B, ∀ a ∈ Z, ∀ b ∈ Z, f a = f b → a = b)))).card ≤
      (ℓ.factorial * (p - 1) ^ ℓ) * (ℓ.factorial * (p - 1) ^ ℓ) * ((k - 1) ^ n / 2 ^ p)
 := by
  intro n k ℓ p A B hk hl hll hlk hkn hp hA hB hAZ hBZ
  classical
  let U : Finset (Finset (Fin n)) := (A ×ˢ B).image (fun q => q.1 ∪ q.2)
  have hU : U.card ≤ ℓ.factorial * (p - 1) ^ ℓ * (ℓ.factorial * (p - 1) ^ ℓ) :=
    Finset.card_image_le.trans (by rw [Finset.card_product]; exact Nat.mul_le_mul hA hB)
  let Us := U.filter (fun W => W.card ≤ ℓ)
  have hUsZ : ∀ Z ∈ Us, Z.card ≤ ℓ := fun Z hZ => (Finset.mem_filter.mp hZ).2
  obtain ⟨A', L, h1, h2, h3, h4, h5, h6⟩ := PEqualNP.Library.L3461 ℓ p Us hp hUsZ
  refine ⟨A', h1, h2, ?_, ?_⟩
  · have hsub : (Finset.univ.filter (fun K : Finset (Fin n) => K.card = k ∧ (∃ Z ∈ A, Z ⊆ K) ∧
        (∃ Z ∈ B, Z ⊆ K) ∧ ¬ ∃ Z ∈ A', Z ⊆ K)) ⊆
        (U.filter (fun W => ¬ W.card ≤ ℓ)).biUnion
          (fun W => Finset.univ.filter (fun K : Finset (Fin n) => K.card = k ∧ W ⊆ K)) := by
      intro K hK
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hK
      obtain ⟨hKc, ⟨X, hX, hXK⟩, ⟨X', hX', hX'K⟩, hno⟩ := hK
      have hWU : X ∪ X' ∈ U :=
        Finset.mem_image.mpr ⟨(X, X'), Finset.mem_product.mpr ⟨hX, hX'⟩, rfl⟩
      have hWK : X ∪ X' ⊆ K := Finset.union_subset hXK hX'K
      rw [Finset.mem_biUnion]
      refine ⟨X ∪ X', Finset.mem_filter.mpr ⟨hWU, ?_⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hKc, hWK⟩⟩
      intro hc
      obtain ⟨Z', hZ', hZ'W⟩ := h3 (X ∪ X') (Finset.mem_filter.mpr ⟨hWU, hc⟩)
      exact hno ⟨Z', hZ', hZ'W.trans hWK⟩
    refine (Finset.card_le_card hsub).trans
      ((PEqualNP.Library.Floor3467.card_biUnion_le_mul _ _ ((n - ℓ - 1).choose (k - ℓ - 1)) ?_).trans ?_)
    · intro W hW
      have hWc := (Finset.mem_filter.mp hW).2
      exact PEqualNP.Library.L3466 n k ℓ W (by omega) hlk hkn
    · exact Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans hU)
  · have hsub : (Finset.univ.filter (fun f : Fin n → Fin (k - 1) =>
        (∃ Z ∈ A', ∀ a ∈ Z, ∀ b ∈ Z, f a = f b → a = b) ∧
        ¬ ((∃ Z ∈ A, ∀ a ∈ Z, ∀ b ∈ Z, f a = f b → a = b) ∧
          (∃ Z ∈ B, ∀ a ∈ Z, ∀ b ∈ Z, f a = f b → a = b)))) ⊆
        L.toFinset.biUnion (fun q => Finset.univ.filter (fun f : Fin n → Fin (k - 1) =>
          (∀ a ∈ q.1, ∀ b ∈ q.1, f a = f b → a = b) ∧
          ∀ Z ∈ q.2, ¬ ∀ a ∈ Z, ∀ b ∈ Z, f a = f b → a = b)) := by
      intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      obtain ⟨hacc, hnot⟩ := hf
      rcases h6 (fun Z => ∀ a ∈ Z, ∀ b ∈ Z, f a = f b → a = b) hacc with
        ⟨Z, hZ, hT⟩ | ⟨q, hq, hT, hP⟩
      · exfalso
        obtain ⟨hZU, -⟩ := Finset.mem_filter.mp hZ
        obtain ⟨⟨X, X'⟩, hXX, hXZ⟩ := Finset.mem_image.mp hZU
        obtain ⟨hX, hX'⟩ := Finset.mem_product.mp hXX
        have hT' : ∀ a ∈ X ∪ X', ∀ b ∈ X ∪ X', f a = f b → a = b := by
          rw [show X ∪ X' = Z from hXZ]; exact hT
        exact hnot ⟨⟨X, hX, fun a ha b hb => hT' a (Finset.mem_union_left _ ha) b
            (Finset.mem_union_left _ hb)⟩,
          ⟨X', hX', fun a ha b hb => hT' a (Finset.mem_union_right _ ha) b
            (Finset.mem_union_right _ hb)⟩⟩
      · rw [Finset.mem_biUnion]
        exact ⟨q, List.mem_toFinset.mpr hq, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT, hP⟩⟩
    refine (Finset.card_le_card hsub).trans
      ((PEqualNP.Library.Floor3467.card_biUnion_le_mul _ _ ((k - 1) ^ n / 2 ^ p) ?_).trans ?_)
    · intro q hq
      obtain ⟨hc, hz, hs⟩ := h5 q (List.mem_toFinset.mp hq)
      have h8 := PEqualNP.Library.Floor3467.r08 n k ℓ p q.1 q.2 hk hll hp hc hz hs
      exact (Nat.le_div_iff_mul_le (by positivity)).mpr h8
    · apply Nat.mul_le_mul_right
      calc L.toFinset.card ≤ L.length := List.toFinset_card_le L
        _ ≤ Us.card := h4
        _ ≤ U.card := Finset.card_filter_le _ _
        _ ≤ ℓ.factorial * (p - 1) ^ ℓ * (ℓ.factorial * (p - 1) ^ ℓ) := hU

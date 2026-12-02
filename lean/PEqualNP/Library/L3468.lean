import Mathlib
import PEqualNP.Library.L3461
import PEqualNP.Library.L3465

/-! L-lib-3468: the OR step of the approximation method (a known result rebuilt; conjecture until checked).
Proof: A' is the pluck closure (L3461) of A ∪ B (at most 2m ≤ m·m sets, all of size at most ℓ, so nothing is
truncated). Every set of A ∪ B contains a set of A', so no containing set is lost. A false accept is, by the
transfer clause, injective on a plucked core but on none of its petals, and R08 (L3465) bounds each such set by
(k-1)^n / 2^p; there are at most |A ∪ B| ≤ m·m plucks. -/

namespace PEqualNP.Library.Floor3468

theorem card_biUnion_le_mul {β γ : Type} [DecidableEq γ] (s : Finset β) (t : β → Finset γ) (c : ℕ)
    (h : ∀ x ∈ s, (t x).card ≤ c) : (s.biUnion t).card ≤ s.card * c := by
  calc (s.biUnion t).card ≤ ∑ x ∈ s, (t x).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ s, c := Finset.sum_le_sum h
    _ = s.card * c := by rw [Finset.sum_const, smul_eq_mul]

end PEqualNP.Library.Floor3468

theorem PEqualNP.Library.L3468 :
∀ (n k ℓ p : ℕ) (A B : Finset (Finset (Fin n))),
  2 ≤ k → 2 ≤ ℓ → ℓ * (ℓ - 1) ≤ k - 1 → 2 ≤ p →
  A.card ≤ ℓ.factorial * (p - 1) ^ ℓ → B.card ≤ ℓ.factorial * (p - 1) ^ ℓ →
  (∀ Z ∈ A, Z.card ≤ ℓ) → (∀ Z ∈ B, Z.card ≤ ℓ) →
  ∃ A' : Finset (Finset (Fin n)), A'.card ≤ ℓ.factorial * (p - 1) ^ ℓ ∧ (∀ Z ∈ A', Z.card ≤ ℓ) ∧
    (∀ K : Finset (Fin n), (∃ Z ∈ A, Z ⊆ K) ∨ (∃ Z ∈ B, Z ⊆ K) → ∃ Z ∈ A', Z ⊆ K) ∧
    (Finset.univ.filter (fun f : Fin n → Fin (k - 1) =>
      (∃ Z ∈ A', ∀ a ∈ Z, ∀ b ∈ Z, f a = f b → a = b) ∧
      ¬ ((∃ Z ∈ A, ∀ a ∈ Z, ∀ b ∈ Z, f a = f b → a = b) ∨ (∃ Z ∈ B, ∀ a ∈ Z, ∀ b ∈ Z, f a = f b → a = b)))).card ≤
      (ℓ.factorial * (p - 1) ^ ℓ) * (ℓ.factorial * (p - 1) ^ ℓ) * ((k - 1) ^ n / 2 ^ p)
 := by
  intro n k ℓ p A B hk hl hll hp hA hB hAZ hBZ
  classical
  set m := ℓ.factorial * (p - 1) ^ ℓ with hm
  have hm2 : 2 ≤ m := by
    have h1 : 2 ≤ ℓ.factorial := hl.trans (Nat.self_le_factorial ℓ)
    have h2 : 1 ≤ (p - 1) ^ ℓ := Nat.one_le_pow _ _ (by omega)
    calc 2 = 2 * 1 := by norm_num
      _ ≤ ℓ.factorial * (p - 1) ^ ℓ := Nat.mul_le_mul h1 h2
  let U : Finset (Finset (Fin n)) := A ∪ B
  have hU : U.card ≤ m * m :=
    calc U.card ≤ A.card + B.card := Finset.card_union_le _ _
      _ ≤ m + m := Nat.add_le_add hA hB
      _ = 2 * m := by ring
      _ ≤ m * m := Nat.mul_le_mul_right _ hm2
  have hUZ : ∀ Z ∈ U, Z.card ≤ ℓ := by
    intro Z hZ
    rcases Finset.mem_union.mp hZ with h | h
    · exact hAZ Z h
    · exact hBZ Z h
  obtain ⟨A', L, h1, h2, h3, h4, h5, h6⟩ := PEqualNP.Library.L3461 ℓ p U hp hUZ
  refine ⟨A', h1, h2, ?_, ?_⟩
  · intro K hK
    obtain ⟨Z, hZU, hZK⟩ : ∃ Z ∈ U, Z ⊆ K := by
      rcases hK with ⟨Z, hZ, hZK⟩ | ⟨Z, hZ, hZK⟩
      · exact ⟨Z, Finset.mem_union_left _ hZ, hZK⟩
      · exact ⟨Z, Finset.mem_union_right _ hZ, hZK⟩
    obtain ⟨Z', hZ', hZ'Z⟩ := h3 Z hZU
    exact ⟨Z', hZ', hZ'Z.trans hZK⟩
  · have hsub : (Finset.univ.filter (fun f : Fin n → Fin (k - 1) =>
        (∃ Z ∈ A', ∀ a ∈ Z, ∀ b ∈ Z, f a = f b → a = b) ∧
        ¬ ((∃ Z ∈ A, ∀ a ∈ Z, ∀ b ∈ Z, f a = f b → a = b) ∨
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
        rcases Finset.mem_union.mp hZ with h | h
        · exact hnot (Or.inl ⟨Z, h, hT⟩)
        · exact hnot (Or.inr ⟨Z, h, hT⟩)
      · rw [Finset.mem_biUnion]
        exact ⟨q, List.mem_toFinset.mpr hq, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT, hP⟩⟩
    refine (Finset.card_le_card hsub).trans
      ((PEqualNP.Library.Floor3468.card_biUnion_le_mul _ _ ((k - 1) ^ n / 2 ^ p) ?_).trans ?_)
    · intro q hq
      obtain ⟨hc, hz, hs⟩ := h5 q (List.mem_toFinset.mp hq)
      have h8 := PEqualNP.Library.L3465 n k ℓ p q.1 q.2 hk hll hp hc hz hs
      exact (Nat.le_div_iff_mul_le (by positivity)).mpr h8
    · apply Nat.mul_le_mul_right
      calc L.toFinset.card ≤ L.length := List.toFinset_card_le L
        _ ≤ U.card := h4
        _ ≤ m * m := hU

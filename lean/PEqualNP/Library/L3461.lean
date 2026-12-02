import Mathlib
import PEqualNP.Library.L3460

/-! L-lib-3461: the pluck closure (a known result rebuilt; conjecture until checked).
Proof: induction on a bound n for |A|. If |A| ≤ ℓ!(p-1)^ℓ keep A with the empty list. Otherwise L3460
gives a sunflower P ⊆ A of p petals with core Y; pass to B = insert Y (A \ P), which is smaller since
p ≥ 2, apply the induction hypothesis to B and prepend (Y, P) to its list. The transfer clause composes:
a T-set of B is Y (then a petal has T, or (Y, P) is a witness) or a member of A. -/

namespace PEqualNP.Library.Floor3461

def Concl {α : Type} [DecidableEq α] (ℓ p : ℕ) (A : Finset (Finset α)) : Prop :=
  ∃ (A' : Finset (Finset α)) (L : List (Finset α × Finset (Finset α))),
    A'.card ≤ ℓ.factorial * (p - 1) ^ ℓ ∧ (∀ Z ∈ A', Z.card ≤ ℓ) ∧
    (∀ Z ∈ A, ∃ Z' ∈ A', Z' ⊆ Z) ∧ L.length ≤ A.card ∧
    (∀ q ∈ L, q.2.card = p ∧ (∀ Z ∈ q.2, Z.card ≤ ℓ) ∧
      ∀ Z₁ ∈ q.2, ∀ Z₂ ∈ q.2, Z₁ ≠ Z₂ → Z₁ ∩ Z₂ = q.1) ∧
    (∀ T : Finset α → Prop, (∃ Z' ∈ A', T Z') →
      (∃ Z ∈ A, T Z) ∨ ∃ q ∈ L, T q.1 ∧ ∀ Z ∈ q.2, ¬ T Z)

theorem base {α : Type} [DecidableEq α] (ℓ p : ℕ) (A : Finset (Finset α))
    (hc : A.card ≤ ℓ.factorial * (p - 1) ^ ℓ) (hZ : ∀ Z ∈ A, Z.card ≤ ℓ) : Concl ℓ p A :=
  ⟨A, [], hc, hZ, fun Z hZA => ⟨Z, hZA, subset_refl Z⟩, by simp, by simp, fun _ hT => Or.inl hT⟩

theorem step {α : Type} [DecidableEq α] (ℓ p : ℕ) (hp : 2 ≤ p) : ∀ (n : ℕ) (A : Finset (Finset α)),
    A.card ≤ n → (∀ Z ∈ A, Z.card ≤ ℓ) → Concl ℓ p A := by
  intro n
  induction n with
  | zero =>
    intro A hA hZ
    exact base ℓ p A (by omega) hZ
  | succ n IH =>
    intro A hAn hZ
    by_cases hc : A.card ≤ ℓ.factorial * (p - 1) ^ ℓ
    · exact base ℓ p A hc hZ
    push_neg at hc
    obtain ⟨Y, P, hPA, hPc, hPY⟩ := PEqualNP.Library.L3460 ℓ p A hZ hc
    have hYsub : ∀ Z ∈ P, Y ⊆ Z := by
      intro Z hZP
      have hne : (P.erase Z).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hZP]; omega
      obtain ⟨W, hW⟩ := hne
      rw [← hPY Z hZP W (Finset.mem_of_mem_erase hW) (Finset.ne_of_mem_erase hW).symm]
      exact Finset.inter_subset_left
    have hPne : P.Nonempty := by rw [← Finset.card_pos]; omega
    obtain ⟨Z0, hZ0⟩ := hPne
    have hYc : Y.card ≤ ℓ := (Finset.card_le_card (hYsub Z0 hZ0)).trans (hZ Z0 (hPA hZ0))
    have hBZ : ∀ Z ∈ insert Y (A \ P), Z.card ≤ ℓ := by
      intro Z hZB
      rcases Finset.mem_insert.mp hZB with h | h
      · rw [h]; exact hYc
      · exact hZ Z (Finset.mem_sdiff.mp h).1
    have hBc : (insert Y (A \ P)).card < A.card := by
      have h1 : (insert Y (A \ P)).card ≤ (A \ P).card + 1 := Finset.card_insert_le _ _
      have h2 : (A \ P).card + P.card = A.card := Finset.card_sdiff_add_card_eq_card hPA
      omega
    obtain ⟨A', L', h1, h2, h3, h4, h5, h6⟩ := IH (insert Y (A \ P)) (by omega) hBZ
    refine ⟨A', (Y, P) :: L', h1, h2, ?_, ?_, ?_, ?_⟩
    · intro Z hZA
      by_cases hZP : Z ∈ P
      · obtain ⟨Z', hZ', hZ'Y⟩ := h3 Y (Finset.mem_insert_self _ _)
        exact ⟨Z', hZ', hZ'Y.trans (hYsub Z hZP)⟩
      · exact h3 Z (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hZA, hZP⟩))
    · simp only [List.length_cons]; omega
    · intro q hq
      rcases List.mem_cons.mp hq with h | h
      · rw [h]; exact ⟨hPc, fun Z hZ' => hZ Z (hPA hZ'), hPY⟩
      · exact h5 q h
    · intro T hT
      rcases h6 T hT with ⟨Z, hZB, hTZ⟩ | ⟨q, hq, hq'⟩
      · rcases Finset.mem_insert.mp hZB with h | h
        · by_cases hex : ∃ W ∈ P, T W
          · obtain ⟨W, hW, hTW⟩ := hex
            exact Or.inl ⟨W, hPA hW, hTW⟩
          · push_neg at hex
            rw [h] at hTZ
            exact Or.inr ⟨(Y, P), by simp, hTZ, hex⟩
        · exact Or.inl ⟨Z, (Finset.mem_sdiff.mp h).1, hTZ⟩
      · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, hq'⟩

end PEqualNP.Library.Floor3461

theorem PEqualNP.Library.L3461 :
∀ {α : Type} [DecidableEq α] (ℓ p : ℕ) (A : Finset (Finset α)),
  2 ≤ p → (∀ Z ∈ A, Z.card ≤ ℓ) →
  ∃ (A' : Finset (Finset α)) (L : List (Finset α × Finset (Finset α))),
    A'.card ≤ ℓ.factorial * (p - 1) ^ ℓ ∧ (∀ Z ∈ A', Z.card ≤ ℓ) ∧
    (∀ Z ∈ A, ∃ Z' ∈ A', Z' ⊆ Z) ∧ L.length ≤ A.card ∧
    (∀ q ∈ L, q.2.card = p ∧ (∀ Z ∈ q.2, Z.card ≤ ℓ) ∧
      ∀ Z₁ ∈ q.2, ∀ Z₂ ∈ q.2, Z₁ ≠ Z₂ → Z₁ ∩ Z₂ = q.1) ∧
    (∀ T : Finset α → Prop, (∃ Z' ∈ A', T Z') →
      (∃ Z ∈ A, T Z) ∨ ∃ q ∈ L, T q.1 ∧ ∀ Z ∈ q.2, ¬ T Z)
 := by
  intro α _ ℓ p A hp hZ
  exact PEqualNP.Library.Floor3461.step ℓ p hp A.card A le_rfl hZ

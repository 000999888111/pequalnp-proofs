import Mathlib
import PEqualNP.Library.L3464

/-!
Row L-lib-3465 (sunflower negatives): induction over the petals with L-lib-3464 as the step.
`E Q` = colourings injective on the core `Y` and not injective on every petal of `Q`. Membership
in `E Q` depends only on colours on `Y` and the petals of `Q`; a new petal `Z ∉ Q` meets each of
them exactly in `Y`, so `E Q` is closed under recolouring `Z \ Y`, and L-lib-3464 halves it.
`Y ⊆ Z` for every petal comes from `2 ≤ p`: `Y = Z ∩ Z'` for any other petal `Z'`.
-/

namespace PEqualNP.Library.Floor3465

/-- Colourings injective on `Y` and not injective on any petal of `Q`. -/
def E {n : ℕ} (c : ℕ) (Y : Finset (Fin n)) (Q : Finset (Finset (Fin n))) :
    Finset (Fin n → Fin c) :=
  Finset.univ.filter (fun f : Fin n → Fin c =>
    (∀ a ∈ Y, ∀ b ∈ Y, f a = f b → a = b) ∧
    ∀ Z ∈ Q, ¬ ∀ a ∈ Z, ∀ b ∈ Z, f a = f b → a = b)

theorem injOn_congr {n c : ℕ} (S : Finset (Fin n)) (f g : Fin n → Fin c)
    (h : ∀ a ∈ S, f a = g a) :
    (∀ a ∈ S, ∀ b ∈ S, f a = f b → a = b) ↔ (∀ a ∈ S, ∀ b ∈ S, g a = g b → a = b) := by
  constructor <;> intro H a ha b hb hab
  · exact H a ha b hb (by rw [h a ha, h b hb]; exact hab)
  · exact H a ha b hb (by rw [← h a ha, ← h b hb]; exact hab)

theorem E_insert {n c : ℕ} (Y Z : Finset (Fin n)) (Q : Finset (Finset (Fin n))) :
    E c Y (insert Z Q) = (E c Y Q).filter (fun f => ¬ ∀ a ∈ Z, ∀ b ∈ Z, f a = f b → a = b) := by
  ext f
  simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, Finset.forall_mem_insert]
  tauto

theorem key (n k ℓ : ℕ) (Y : Finset (Fin n)) (P : Finset (Finset (Fin n)))
    (hk : 2 ≤ k) (hℓ : ℓ * (ℓ - 1) ≤ k - 1) (hZℓ : ∀ Z ∈ P, Z.card ≤ ℓ)
    (hsun : ∀ Z₁ ∈ P, ∀ Z₂ ∈ P, Z₁ ≠ Z₂ → Z₁ ∩ Z₂ = Y) (hYsub : ∀ Z ∈ P, Y ⊆ Z) :
    ∀ Q : Finset (Finset (Fin n)), Q ⊆ P → (E (k - 1) Y Q).card * 2 ^ Q.card ≤ (k - 1) ^ n := by
  intro Q
  refine Finset.induction_on Q ?_ ?_
  · intro _
    rw [Finset.card_empty, pow_zero, mul_one]
    calc (E (k - 1) Y ∅).card ≤ (Finset.univ : Finset (Fin n → Fin (k - 1))).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = (k - 1) ^ n := by simp [Finset.card_univ, Fintype.card_fun]
  · intro Z Q hZQ ih hsub
    have hZP : Z ∈ P := hsub (Finset.mem_insert_self _ _)
    have hQP : Q ⊆ P := (Finset.subset_insert _ _).trans hsub
    have hclos : ∀ f g : Fin n → Fin (k - 1), (∀ a, a ∉ Z \ Y → f a = g a) →
        (f ∈ E (k - 1) Y Q ↔ g ∈ E (k - 1) Y Q) := by
      intro f g hfg
      have hY : ∀ a ∈ Y, f a = g a := fun a ha => hfg a (fun h => (Finset.mem_sdiff.mp h).2 ha)
      have hQ' : ∀ Z' ∈ Q, ∀ a ∈ Z', f a = g a := by
        intro Z' hZ' a ha
        apply hfg a
        intro h
        obtain ⟨haZ, haY⟩ := Finset.mem_sdiff.mp h
        have hne : Z ≠ Z' := fun e => hZQ (e ▸ hZ')
        have hm : a ∈ Z ∩ Z' := Finset.mem_inter.mpr ⟨haZ, ha⟩
        rw [hsun Z hZP Z' (hQP hZ') hne] at hm
        exact haY hm
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_congr (injOn_congr Y f g hY)
        (forall₂_congr fun Z' hZ' => not_congr (injOn_congr Z' f g (hQ' Z' hZ')))
    have hinjE : ∀ f ∈ E (k - 1) Y Q, ∀ a ∈ Y, ∀ b ∈ Y, f a = f b → a = b :=
      fun f hf => (Finset.mem_filter.mp hf).2.1
    have h2 := PEqualNP.Library.L3464 n k ℓ Y Z (E (k - 1) Y Q) hk hℓ (hZℓ Z hZP)
      (hYsub Z hZP) hclos hinjE
    have hcard : (insert Z Q).card = Q.card + 1 := by
      first
        | exact Finset.card_insert_of_not_mem hZQ
        | exact Finset.card_insert_of_notMem hZQ
    rw [E_insert, hcard, pow_succ]
    calc ((E (k - 1) Y Q).filter (fun f => ¬ ∀ a ∈ Z, ∀ b ∈ Z, f a = f b → a = b)).card
          * (2 ^ Q.card * 2)
        = (2 * ((E (k - 1) Y Q).filter
            (fun f => ¬ ∀ a ∈ Z, ∀ b ∈ Z, f a = f b → a = b)).card) * 2 ^ Q.card := by ring
      _ ≤ (E (k - 1) Y Q).card * 2 ^ Q.card := Nat.mul_le_mul_right _ h2
      _ ≤ (k - 1) ^ n := ih hQP

end PEqualNP.Library.Floor3465

theorem PEqualNP.Library.L3465 : ∀ (n k ℓ p : ℕ) (Y : Finset (Fin n)) (P : Finset (Finset (Fin n))),
  2 ≤ k → ℓ * (ℓ - 1) ≤ k - 1 → 2 ≤ p → P.card = p → (∀ Z ∈ P, Z.card ≤ ℓ) →
  (∀ Z₁ ∈ P, ∀ Z₂ ∈ P, Z₁ ≠ Z₂ → Z₁ ∩ Z₂ = Y) →
  (Finset.univ.filter (fun f : Fin n → Fin (k - 1) =>
    (∀ a ∈ Y, ∀ b ∈ Y, f a = f b → a = b) ∧
    ∀ Z ∈ P, ¬ ∀ a ∈ Z, ∀ b ∈ Z, f a = f b → a = b)).card * 2 ^ p ≤ (k - 1) ^ n := by
  intro n k ℓ p Y P hk hℓ hp hPc hZℓ hsun
  have hYsub : ∀ Z ∈ P, Y ⊆ Z := by
    intro Z hZ
    obtain ⟨A, hA, B, hB, hAB⟩ := Finset.one_lt_card.mp (by omega : 1 < P.card)
    have hex : ∃ Z' ∈ P, Z ≠ Z' := by
      by_cases hZA : Z = A
      · exact ⟨B, hB, hZA ▸ hAB⟩
      · exact ⟨A, hA, hZA⟩
    obtain ⟨Z', hZ', hne⟩ := hex
    rw [← hsun Z hZ Z' hZ' hne]
    exact Finset.inter_subset_left
  have := PEqualNP.Library.Floor3465.key n k ℓ Y P hk hℓ hZℓ hsun hYsub P subset_rfl
  rw [hPc] at this
  exact this

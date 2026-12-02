import Mathlib
import PEqualNP.Library.L3462

/-!
Row L-lib-3464 (one-petal step): if membership in `E` does not depend on the colours of `Z \ Y`
and every member is injective on `Y`, at most half of `E` fails to be injective on `Z`.
Double counting: for a pair `(x, y)` with `x ∈ Z \ Y`, overwriting the colour at `x` is an
injection `Fin c × {f ∈ E | f x = f y} → E`; then a union bound over the pairs of `Z` that are
not inside `Y`, as in L-lib-3463.
-/

namespace PEqualNP.Library.Floor3464

/-- The members of `E` that agree on the two points of the pair `p`. -/
def S {n c : ℕ} (E : Finset (Fin n → Fin c)) (p : Fin n × Fin n) : Finset (Fin n → Fin c) :=
  E.filter (fun f => f p.1 = f p.2)

/-- Recolouring the free point `x` injects `Fin c × {f ∈ E | f x = f y}` into `E`. -/
theorem collision_le {n c : ℕ} (W : Finset (Fin n)) (E : Finset (Fin n → Fin c))
    (hE : ∀ f g : Fin n → Fin c, (∀ a, a ∉ W → f a = g a) → (f ∈ E ↔ g ∈ E))
    (x y : Fin n) (hx : x ∈ W) (hxy : x ≠ y) :
    c * (E.filter (fun f => f x = f y)).card ≤ E.card := by
  have hcard : ((Finset.univ : Finset (Fin c)) ×ˢ (E.filter (fun f => f x = f y))).card
      = c * (E.filter (fun f => f x = f y)).card := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
  rw [← hcard]
  apply Finset.card_le_card_of_injOn (fun q => Function.update q.2 x q.1)
  · intro q hq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter] at hq
    have hq2 : q.2 ∈ E := hq.2.1
    refine (hE q.2 (Function.update q.2 x q.1) ?_).mp hq2
    intro a ha
    have hax : a ≠ x := fun h => ha (h ▸ hx)
    rw [Function.update_of_ne hax]
  · intro q hq r hr h
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter] at hq hr
    have h' : Function.update q.2 x q.1 = Function.update r.2 x r.1 := h
    have hx1 : q.1 = r.1 := by
      have := congrFun h' x
      simpa using this
    have hy1 : q.2 y = r.2 y := by
      have := congrFun h' y
      rwa [Function.update_of_ne hxy.symm, Function.update_of_ne hxy.symm] at this
    have h2 : q.2 = r.2 := by
      funext a
      by_cases hax : a = x
      · subst hax
        rw [hq.2.2, hr.2.2, hy1]
      · have := congrFun h' a
        rwa [Function.update_of_ne hax, Function.update_of_ne hax] at this
    exact Prod.ext hx1 h2

end PEqualNP.Library.Floor3464

theorem PEqualNP.Library.L3464 : ∀ (n k ℓ : ℕ) (Y Z : Finset (Fin n)) (E : Finset (Fin n → Fin (k - 1))),
  2 ≤ k → ℓ * (ℓ - 1) ≤ k - 1 → Z.card ≤ ℓ → Y ⊆ Z →
  (∀ f g : Fin n → Fin (k - 1), (∀ a, a ∉ Z \ Y → f a = g a) → (f ∈ E ↔ g ∈ E)) →
  (∀ f ∈ E, ∀ a ∈ Y, ∀ b ∈ Y, f a = f b → a = b) →
  2 * (E.filter (fun f => ¬ ∀ a ∈ Z, ∀ b ∈ Z, f a = f b → a = b)).card ≤ E.card := by
  intro n k ℓ Y Z E hk hℓ hZ hYZ hE hinj
  have hc1 : 1 ≤ (k - 1) := by omega
  set B := E.filter (fun f => ¬ ∀ a ∈ Z, ∀ b ∈ Z, f a = f b → a = b) with hB
  set P := Z.offDiag.filter (fun p : Fin n × Fin n => p.1 < p.2) with hPdef
  set Q := P.filter (fun p : Fin n × Fin n => ¬ (p.1 ∈ Y ∧ p.2 ∈ Y)) with hQdef
  have hsub : B ⊆ Q.biUnion (PEqualNP.Library.Floor3464.S E) := by
    intro f hf
    simp only [hB, Finset.mem_filter, not_forall] at hf
    obtain ⟨hfE, a, ha, b, hb, hfab, hne⟩ := hf
    have hnY : ¬ (a ∈ Y ∧ b ∈ Y) := fun h => hne (hinj f hfE a h.1 b h.2 hfab)
    rw [Finset.mem_biUnion]
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨(a, b), by simp [hQdef, hPdef, Finset.mem_offDiag, ha, hb, hne, h]; exact fun h1 h2 => hnY ⟨h1, h2⟩,
        by simp [PEqualNP.Library.Floor3464.S, hfab, hfE]⟩
    · refine ⟨(b, a), ?_, by simp [PEqualNP.Library.Floor3464.S, hfab, hfE]⟩
      have hnY' : ¬ (b ∈ Y ∧ a ∈ Y) := fun h' => hnY ⟨h'.2, h'.1⟩
      simp [hQdef, hPdef, Finset.mem_offDiag, ha, hb, Ne.symm hne, h]
      exact fun h1 h2 => hnY' ⟨h1, h2⟩
  have hS : ∀ p ∈ Q, (k - 1) * (PEqualNP.Library.Floor3464.S E p).card ≤ E.card := by
    intro p hp
    simp only [hQdef, hPdef, Finset.mem_filter, Finset.mem_offDiag] at hp
    obtain ⟨⟨⟨h1, h2, h3⟩, _⟩, h4⟩ := hp
    by_cases h1Y : p.1 ∈ Y
    · have h2Y : p.2 ∉ Y := fun h => h4 ⟨h1Y, h⟩
      have hW : p.2 ∈ Z \ Y := Finset.mem_sdiff.mpr ⟨h2, h2Y⟩
      have := PEqualNP.Library.Floor3464.collision_le (Z \ Y) E hE p.2 p.1 hW (Ne.symm h3)
      have heq : E.filter (fun f => f p.2 = f p.1) = PEqualNP.Library.Floor3464.S E p := by
        unfold PEqualNP.Library.Floor3464.S
        exact Finset.filter_congr (fun f _ => eq_comm)
      rw [heq] at this
      exact this
    · have hW : p.1 ∈ Z \ Y := Finset.mem_sdiff.mpr ⟨h1, h1Y⟩
      exact PEqualNP.Library.Floor3464.collision_le (Z \ Y) E hE p.1 p.2 hW h3
  have hbad : (k - 1) * B.card ≤ Q.card * E.card := by
    calc (k - 1) * B.card ≤ (k - 1) * (Q.biUnion (PEqualNP.Library.Floor3464.S E)).card :=
          Nat.mul_le_mul_left _ (Finset.card_le_card hsub)
      _ ≤ (k - 1) * ∑ p ∈ Q, (PEqualNP.Library.Floor3464.S E p).card :=
          Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ = ∑ p ∈ Q, (k - 1) * (PEqualNP.Library.Floor3464.S E p).card := Finset.mul_sum _ _ _
      _ ≤ ∑ p ∈ Q, E.card := Finset.sum_le_sum hS
      _ = Q.card * E.card := by rw [Finset.sum_const, smul_eq_mul]
  have hP : 2 * P.card ≤ (k - 1) := by
    have h1 : P.card + (Z.offDiag.filter (fun p : Fin n × Fin n => ¬ p.1 < p.2)).card
        = Z.offDiag.card := by
      first
        | exact Finset.card_filter_add_card_filter_not _
        | exact Finset.filter_card_add_filter_neg_card_eq_card _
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
  have hQ : Q.card ≤ P.card := Finset.card_filter_le _ _
  have hfin : (k - 1) * (2 * B.card) ≤ (k - 1) * E.card := by
    calc (k - 1) * (2 * B.card) = 2 * ((k - 1) * B.card) := by ring
      _ ≤ 2 * (Q.card * E.card) := Nat.mul_le_mul_left _ hbad
      _ = (2 * Q.card) * E.card := by ring
      _ ≤ (k - 1) * E.card := Nat.mul_le_mul_right _ (by omega)
  exact Nat.le_of_mul_le_mul_left hfin (by omega)

import Mathlib

namespace PEqualNP.Outside.L_pcx_089

private def prefixCount {n : ℕ} (x y : Fin n → Bool) (i : ℕ) : ℕ :=
  (Finset.univ.filter (fun k : Fin n => k.val < i ∧ x k ≠ y k)).card

private lemma prefixStep {n : ℕ} (x y : Fin n → Bool) (i : ℕ) (hi : i < n) :
    prefixCount x y (i + 1) = prefixCount x y i +
      (if x ⟨i, hi⟩ ≠ y ⟨i, hi⟩ then 1 else 0) := by
  let j : Fin n := ⟨i, hi⟩
  change _ = _ + (if x j ≠ y j then 1 else 0)
  by_cases hj : x j ≠ y j
  · have hs : (Finset.univ.filter (fun k : Fin n => k.val < i + 1 ∧ x k ≠ y k)) =
        insert j (Finset.univ.filter (fun k : Fin n => k.val < i ∧ x k ≠ y k)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      change (k.val < i + 1 ∧ x k ≠ y k) ↔ k.val = i ∨ (k.val < i ∧ x k ≠ y k)
      constructor
      · intro h
        by_cases e : k.val = i
        · exact Or.inl e
        · exact Or.inr ⟨by omega, h.2⟩
      · rintro (e | h)
        · have e' : k = j := Fin.ext e
          exact ⟨by omega, e' ▸ hj⟩
        · exact ⟨by omega, h.2⟩
    unfold prefixCount
    rw [hs, Finset.card_insert_of_notMem]
    · simp [hj]
    · simp [j]
  · have hs : (Finset.univ.filter (fun k : Fin n => k.val < i + 1 ∧ x k ≠ y k)) =
        (Finset.univ.filter (fun k : Fin n => k.val < i ∧ x k ≠ y k)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        refine ⟨?_, h.2⟩
        by_contra hn
        have e : k = j := Fin.ext (by change k.val = i; omega)
        exact hj (e ▸ h.2)
      · intro h
        exact ⟨by omega, h.2⟩
    unfold prefixCount
    rw [hs, ite_eq_right hj, Nat.add_zero]

private abbrev down {n : ℕ} (x y : Fin n → Bool) (i : ℕ) : Prop :=
  2 ≤ i ∧ Odd (prefixCount x y (i - 1)) ∧ ¬ Odd (prefixCount x y i)

private lemma countDown {n : ℕ} (x y : Fin n → Bool) (i : ℕ) (hi : i ≤ n) :
    ((Finset.range (i + 1)).filter (down x y)).card = prefixCount x y i / 2 := by
  classical
  induction i with
  | zero =>
    simp [Finset.range_add_one, down, prefixCount]
  | succ i ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    have h := ih (by omega)
    have hstep := prefixStep x y i (by omega)
    have hzero : prefixCount x y 0 = 0 := by simp [prefixCount]
    have hn : i + 1 ∉ (Finset.range (i + 1)).filter (down x y) := by simp
    by_cases hd : down x y (i + 1)
    · rw [ite_eq_left hd, Finset.card_insert_of_notMem hn, h]
      simp only [down, Nat.add_sub_cancel, Nat.odd_iff] at hd
      split at hstep <;> omega
    · rw [ite_eq_right hd, h]
      simp only [down, Nat.add_sub_cancel, Nat.odd_iff] at hd
      by_cases hz : i = 0
      · subst i
        rw [hzero] at hstep ⊢
        split at hstep <;> omega
      · split at hstep <;> omega

private lemma oddDistance {n : ℕ} (x y : Fin n → Bool)
    (hx : Odd (Finset.univ.filter (fun k => x k = true)).card)
    (hy : Even (Finset.univ.filter (fun k => y k = true)).card) :
    Odd (prefixCount x y n) := by
  have hcard : prefixCount x y n = hammingDist x y := by
    simp [prefixCount, hammingDist]
  have hsum : hammingDist x y +
        2 * (Finset.univ.filter (fun k => x k = true ∧ y k = true)).card =
      (Finset.univ.filter (fun k => x k = true)).card +
      (Finset.univ.filter (fun k => y k = true)).card := by
    have weight (p : Fin n → Prop) [DecidablePred p] :
        (Finset.univ.filter p).card = ∑ k : Fin n, if p k then 1 else 0 := by
      simpa only [Nat.cast_id] using
        (Finset.natCast_card_filter (R := ℕ) p (Finset.univ : Finset (Fin n)))
    unfold hammingDist
    rw [weight (fun k => x k ≠ y k), weight (fun k => x k = true ∧ y k = true),
      weight (fun k => x k = true), weight (fun k => y k = true),
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    cases h₁ : x k <;> cases h₂ : y k <;> simp [h₁, h₂]
  rw [hcard, Nat.odd_iff]
  rw [Nat.odd_iff] at hx
  rw [Nat.even_iff] at hy
  omega

end PEqualNP.Outside.L_pcx_089

theorem PEqualNP.Outside.L_pcx_089 : (∀ (n : ℕ) (x y : Fin n → Bool), Odd (Finset.univ.filter (fun k => x k = true)).card → Even (Finset.univ.filter (fun k => y k = true)).card → hammingDist x y = 2 * ((Finset.range n).filter (fun i => 2 ≤ i ∧ Odd (Finset.univ.filter (fun k : Fin n => k.val < i - 1 ∧ x k ≠ y k)).card ∧ ¬ Odd (Finset.univ.filter (fun k : Fin n => k.val < i ∧ x k ≠ y k)).card)).card + 1) := by
  classical
  intro n x y hx hy
  have hodd := PEqualNP.Outside.L_pcx_089.oddDistance x y hx hy
  have hcount := PEqualNP.Outside.L_pcx_089.countDown x y n (Nat.le_refl n)
  have hn : ¬ PEqualNP.Outside.L_pcx_089.down x y n := fun h => h.2.2 hodd
  rw [Finset.range_add_one, Finset.filter_insert, ite_eq_right hn] at hcount
  have hp : PEqualNP.Outside.L_pcx_089.prefixCount x y n = hammingDist x y := by
    simp [PEqualNP.Outside.L_pcx_089.prefixCount, hammingDist]
  rw [Nat.odd_iff] at hodd
  change hammingDist x y =
    2 * ((Finset.range n).filter (PEqualNP.Outside.L_pcx_089.down x y)).card + 1
  omega

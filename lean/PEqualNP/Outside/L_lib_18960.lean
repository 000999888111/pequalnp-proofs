import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_18960 : (∀ (k : ℕ),
  (1 : ℚ) / 3 -
    (((Finset.univ : Finset (Fin (2 * k + 1) → ZMod 3)).filter (fun s =>
      (∀ i : Fin (2 * k + 1), s i ≠ 0) ∧
      (Finset.univ : Finset (Fin (2 * k + 1))).sum s = 0)).card : ℚ) /
      (2 : ℚ) ^ (2 * k + 1) =
  1 / (3 * (4 : ℚ) ^ k)) := by
  have n0 : (0 : ZMod 3) = 0 := rfl
  have n10 : (1 : ZMod 3) ≠ 0 := by decide
  have n20 : (2 : ZMod 3) ≠ 0 := by decide

  have hcount : ∀ (L : ℕ) (t : ZMod 3),
      ((Finset.univ : Finset (Fin (L + 1) → ZMod 3)).filter
          (fun s => (∀ i, s i ≠ 0) ∧ (Finset.univ : Finset (Fin (L + 1))).sum s = t)).card
        = ((Finset.univ : Finset (Fin L → ZMod 3)).filter
            (fun s => (∀ i, s i ≠ 0) ∧ (Finset.univ : Finset (Fin L)).sum s = t - 1)).card
          + ((Finset.univ : Finset (Fin L → ZMod 3)).filter
            (fun s => (∀ i, s i ≠ 0) ∧ (Finset.univ : Finset (Fin L)).sum s = t - 2)).card := by
    intro L t
    rw [Finset.card_filter, Finset.card_filter, Finset.card_filter,
      ← (Fin.consEquiv (fun _ : Fin (L + 1) => ZMod 3)).sum_comp, Fintype.sum_prod_type]
    have h3 : ∀ g : ZMod 3 → ℕ, (∑ j : ZMod 3, g j) = g 0 + g 1 + g 2 := fun g => Fin.sum_univ_three g
    rw [h3]
    have z : (∑ s : Fin L → ZMod 3, if (∀ i, (Fin.consEquiv (fun _ : Fin (L + 1) => ZMod 3)) (0, s) i ≠ 0) ∧
        (Finset.univ : Finset (Fin (L + 1))).sum ((Fin.consEquiv (fun _ : Fin (L + 1) => ZMod 3)) (0, s)) = t then 1 else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro s _
      have hne : ¬ ((∀ i, (Fin.consEquiv (fun _ : Fin (L + 1) => ZMod 3)) (0, s) i ≠ 0) ∧
          (Finset.univ : Finset (Fin (L + 1))).sum ((Fin.consEquiv (fun _ : Fin (L + 1) => ZMod 3)) (0, s)) = t) := by
        intro h
        exact h.1 0 (by simp [Fin.consEquiv])
      simp only [hne, ite_false]
    rw [z, zero_add]
    congr 1
    · apply Finset.sum_congr rfl
      intro s _
      simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, Fin.sum_univ_succ]
      congr 1
      apply propext
      constructor
      · rintro ⟨⟨_, h2⟩, h3⟩
        exact ⟨h2, by rw [← h3]; ring⟩
      · rintro ⟨h2, h3⟩
        exact ⟨⟨n10, h2⟩, by rw [h3]; ring⟩
    · apply Finset.sum_congr rfl
      intro s _
      simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, Fin.sum_univ_succ]
      congr 1
      apply propext
      constructor
      · rintro ⟨⟨_, h2⟩, h3⟩
        exact ⟨h2, by rw [← h3]; ring⟩
      · rintro ⟨h2, h3⟩
        exact ⟨⟨n20, h2⟩, by rw [h3]; ring⟩
  have three : ∀ u : ZMod 3, u = 0 ∨ u = 1 ∨ u = 2 := by decide
  obtain ⟨e, he_def⟩ : ∃ e : ZMod 3 → ℤ, ∀ u, e u = if u = 0 then 2 else -1 := ⟨_, fun _ => rfl⟩
  have he : ∀ t : ZMod 3, e (t - 1) + e (t - 2) = -e t := by
    intro t
    simp only [he_def]
    revert t
    decide

  have closed : ∀ (L : ℕ) (t : ZMod 3),
      3 * (((Finset.univ : Finset (Fin L → ZMod 3)).filter
          (fun s => (∀ i, s i ≠ 0) ∧ (Finset.univ : Finset (Fin L)).sum s = t)).card : ℤ)
        = 2 ^ L + e t * (-1) ^ L := by
    intro L
    induction L with
    | zero =>
      intro t
      rw [he_def]
      revert t
      decide
    | succ L ih =>
      intro t
      rw [hcount L t]
      push_cast
      rw [mul_add, ih (t - 1), ih (t - 2)]
      linear_combination (-1 : ℤ) ^ L * he t
  intro k
  have hc := closed (2 * k + 1) 0
  have e0 : e 0 = 2 := by rw [he_def]; decide
  have hodd : ((-1 : ℤ)) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  rw [e0, hodd] at hc
  have hq : (((Finset.univ : Finset (Fin (2 * k + 1) → ZMod 3)).filter
          (fun s => (∀ i, s i ≠ 0) ∧ (Finset.univ : Finset (Fin (2 * k + 1))).sum s = 0)).card : ℚ)
        = ((2 : ℚ) ^ (2 * k + 1) - 2) / 3 := by
    have h := congrArg (fun z : ℤ => (z : ℚ)) hc
    push_cast at h
    linarith
  have h4 : (4 : ℚ) ^ k = 2 ^ (2 * k) := by rw [pow_mul]; norm_num
  rw [hq, h4]
  have hpos : (0 : ℚ) < 2 ^ (2 * k) := by positivity
  rw [pow_succ]
  field_simp
  ring

import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_18540 : (let u1 : ZMod 3 → ℤ := fun a => if a = 0 then 2 else -1;
let u2 : ZMod 3 → ℤ := fun a => if a = 0 then 0 else if a = 1 then 1 else -1;
∀ (n k : ℕ) (adj0 adj1 : Fin n → Fin n → Bool) (c : Fin n → ZMod 3),
  (∀ v w : Fin n, adj0 v w = true → c v ≠ c w) →
  (∀ (v : Fin n) (a : ZMod 3), a ≠ c v →
    (Finset.univ.filter (fun w : Fin n => adj0 v w = true ∧ c w = a)).card = k) →
  let diffDeg : Fin n → ℕ := fun v => (Finset.univ.filter (fun w : Fin n => adj0 v w ≠ adj1 v w)).card;
  let r1 : Fin n → ℤ := fun v =>
    (Finset.univ.filter (fun w : Fin n => adj1 v w = true)).sum (fun w => u1 (c w)) + (k : ℤ) * u1 (c v);
  let r2 : Fin n → ℤ := fun v =>
    (Finset.univ.filter (fun w : Fin n => adj1 v w = true)).sum (fun w => u2 (c w)) + (k : ℤ) * u2 (c v);
  (∀ v : Fin n, diffDeg v = 0 → r1 v = 0 ∧ r2 v = 0) ∧
  (∀ v : Fin n, r1 v * r1 v + 3 * r2 v * r2 v ≤ 4 * (diffDeg v : ℤ) * (diffDeg v : ℤ)) ∧
  ((Finset.univ.filter (fun v : Fin n => r1 v ≠ 0 ∨ r2 v ≠ 0)).card ≤
    (Finset.univ.filter (fun p : Fin n × Fin n => adj0 p.1 p.2 ≠ adj1 p.1 p.2)).card)) := by
  intro u1 u2 n k adj0 adj1 c hprop hequi diffDeg r1 r2
  have three : ∀ a : ZMod 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  have n01 : (0 : ZMod 3) ≠ 1 := by decide
  have n02 : (0 : ZMod 3) ≠ 2 := by decide
  have n10 : (1 : ZMod 3) ≠ 0 := by decide
  have n12 : (1 : ZMod 3) ≠ 2 := by decide
  have n20 : (2 : ZMod 3) ≠ 0 := by decide
  have n21 : (2 : ZMod 3) ≠ 1 := by decide

  have hsum0 : ∀ (f : ZMod 3 → ℤ), f 0 + f 1 + f 2 = 0 → ∀ v : Fin n,
      (Finset.univ.filter (fun w : Fin n => adj0 v w = true)).sum (fun w => f (c w)) = -(k : ℤ) * f (c v) := by
    intro f hf v
    rw [← Finset.sum_fiberwise (Finset.univ.filter (fun w : Fin n => adj0 v w = true)) c (fun w => f (c w))]
    have hfib : ∀ j : ZMod 3,
        (∑ i ∈ (Finset.univ.filter (fun w : Fin n => adj0 v w = true)).filter (fun i => c i = j), f (c i))
          = if j = c v then 0 else (k : ℤ) * f j := by
      intro j
      have hcongr : (∑ i ∈ (Finset.univ.filter (fun w : Fin n => adj0 v w = true)).filter (fun i => c i = j), f (c i))
          = (∑ i ∈ (Finset.univ.filter (fun w : Fin n => adj0 v w = true)).filter (fun i => c i = j), f j) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [(Finset.mem_filter.mp hi).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, Finset.filter_filter]
      split_ifs with hj
      · have hempty : Finset.univ.filter (fun w : Fin n => adj0 v w = true ∧ c w = j) = ∅ := by
          apply Finset.filter_eq_empty_iff.mpr
          intro w _ hw
          exact hprop v w hw.1 (by rw [hw.2, hj])
        rw [hempty]; simp
      · rw [hequi v j hj]
    rw [Finset.sum_congr rfl (fun j _ => hfib j)]
    have hthree : ∀ g : ZMod 3 → ℤ, (∑ j : ZMod 3, g j) = g 0 + g 1 + g 2 := fun g => Fin.sum_univ_three g
    rw [hthree]
    rcases three (c v) with h | h | h <;> rw [h] <;> simp [n01, n02, n10, n12, n20, n21] <;> linear_combination (↑k : ℤ) * hf

  have hdiff : ∀ (f : ZMod 3 → ℤ) (v : Fin n),
      (Finset.univ.filter (fun w : Fin n => adj1 v w = true)).sum (fun w => f (c w))
        - (Finset.univ.filter (fun w : Fin n => adj0 v w = true)).sum (fun w => f (c w))
        = (Finset.univ.filter (fun w : Fin n => adj0 v w ≠ adj1 v w)).sum
            (fun w => if adj1 v w = true then f (c w) else -f (c w)) := by
    intro f v
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro w _
    cases adj0 v w <;> cases adj1 v w <;> simp
  have hr : ∀ (f : ZMod 3 → ℤ), f 0 + f 1 + f 2 = 0 → ∀ v : Fin n,
      (Finset.univ.filter (fun w : Fin n => adj1 v w = true)).sum (fun w => f (c w)) + (k : ℤ) * f (c v)
        = (Finset.univ.filter (fun w : Fin n => adj0 v w ≠ adj1 v w)).sum
            (fun w => if adj1 v w = true then f (c w) else -f (c w)) := by
    intro f hf v
    have h1 := hdiff f v
    have h0 := hsum0 f hf v
    linear_combination h1 + h0
  have hu1 : u1 0 + u1 1 + u1 2 = 0 := by simp only [u1]; decide
  have hu2 : u2 0 + u2 1 + u2 2 = 0 := by simp only [u2]; decide
  have hsq : ∀ a : ZMod 3, u1 a ^ 2 + 3 * u2 a ^ 2 = 4 := by simp only [u1, u2]; decide
  have claim1 : ∀ v : Fin n, diffDeg v = 0 → r1 v = 0 ∧ r2 v = 0 := by
    intro v hv
    have e : Finset.univ.filter (fun w : Fin n => adj0 v w ≠ adj1 v w) = ∅ := Finset.card_eq_zero.mp hv
    constructor
    · show (Finset.univ.filter (fun w : Fin n => adj1 v w = true)).sum (fun w => u1 (c w)) + (k : ℤ) * u1 (c v) = 0
      rw [hr u1 hu1 v, e, Finset.sum_empty]
    · show (Finset.univ.filter (fun w : Fin n => adj1 v w = true)).sum (fun w => u2 (c w)) + (k : ℤ) * u2 (c v) = 0
      rw [hr u2 hu2 v, e, Finset.sum_empty]
  refine ⟨claim1, ?_, ?_⟩
  · intro v
    have e1 := hr u1 hu1 v
    have e2 := hr u2 hu2 v
    set D := Finset.univ.filter (fun w : Fin n => adj0 v w ≠ adj1 v w) with hDdef
    set g1 : Fin n → ℤ := fun w => if adj1 v w = true then u1 (c w) else -u1 (c w) with hg1
    set g2 : Fin n → ℤ := fun w => if adj1 v w = true then u2 (c w) else -u2 (c w) with hg2
    have hg : ∀ w, g1 w ^ 2 + 3 * g2 w ^ 2 = 4 := by
      intro w
      have := hsq (c w)
      simp only [hg1, hg2]
      split_ifs <;> linear_combination this
    have cs1 : (∑ w ∈ D, g1 w) ^ 2 ≤ (D.card : ℤ) * ∑ w ∈ D, g1 w ^ 2 := sq_sum_le_card_mul_sum_sq
    have cs2 : (∑ w ∈ D, g2 w) ^ 2 ≤ (D.card : ℤ) * ∑ w ∈ D, g2 w ^ 2 := sq_sum_le_card_mul_sum_sq
    have hsumg : ∑ w ∈ D, (g1 w ^ 2 + 3 * g2 w ^ 2) = 4 * (D.card : ℤ) := by
      rw [Finset.sum_congr rfl (fun w _ => hg w)]
      simp [mul_comm]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsumg
    have h3 : (D.card : ℤ) * (∑ w ∈ D, g1 w ^ 2) + 3 * ((D.card : ℤ) * ∑ w ∈ D, g2 w ^ 2) = 4 * (D.card : ℤ) * (D.card : ℤ) := by
      linear_combination (D.card : ℤ) * hsumg
    have hr1 : r1 v = ∑ w ∈ D, g1 w := e1
    have hr2 : r2 v = ∑ w ∈ D, g2 w := e2
    have hdd : (diffDeg v : ℤ) = (D.card : ℤ) := rfl
    rw [hr1, hr2, hdd]
    nlinarith [cs1, cs2, h3]
  · have hsub : (Finset.univ.filter (fun v : Fin n => r1 v ≠ 0 ∨ r2 v ≠ 0)) ⊆ Finset.univ.filter (fun v : Fin n => diffDeg v ≠ 0) := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      intro h0
      have := claim1 v h0
      rcases hv with h | h
      · exact h this.1
      · exact h this.2
    have hpairs : (Finset.univ.filter (fun p : Fin n × Fin n => adj0 p.1 p.2 ≠ adj1 p.1 p.2)).card = ∑ v : Fin n, diffDeg v := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro v _
      show _ = (Finset.univ.filter (fun w : Fin n => adj0 v w ≠ adj1 v w)).card
      rw [Finset.card_filter]
    have hle : (Finset.univ.filter (fun v : Fin n => diffDeg v ≠ 0)).card ≤ ∑ v : Fin n, diffDeg v := by
      calc (Finset.univ.filter (fun v : Fin n => diffDeg v ≠ 0)).card
          = ∑ v ∈ Finset.univ.filter (fun v : Fin n => diffDeg v ≠ 0), 1 := Finset.card_eq_sum_ones _
        _ ≤ ∑ v ∈ Finset.univ.filter (fun v : Fin n => diffDeg v ≠ 0), diffDeg v := by
            apply Finset.sum_le_sum
            intro v hv
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
            omega
        _ ≤ ∑ v : Fin n, diffDeg v := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := hle
      _ = _ := hpairs.symm

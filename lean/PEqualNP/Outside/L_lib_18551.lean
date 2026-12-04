import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_18551 : (let u1 : ZMod 3 → ℤ := fun x => if x = 0 then 2 else -1;
let u2 : ZMod 3 → ℤ := fun x => if x = 0 then 0 else if x = 1 then 1 else -1;
(∀ (n k : ℕ) (adj : Fin n → Fin n → Bool) (c : Fin n → ZMod 3),
  (∀ u v : Fin n, adj u v = true → c v ≠ c u) →
  (∀ u : Fin n, (Finset.univ.filter (fun v : Fin n => adj u v = true ∧ c v = c u + 1)).card = k ∧
    (Finset.univ.filter (fun v : Fin n => adj u v = true ∧ c v = c u + 2)).card = k) →
  ∀ u v : Fin n, adj u v = true →
    (((Finset.univ.filter (fun w : Fin n => adj u w = true ∧ w ≠ v)).card : ℤ) = 2 * (k : ℤ) - 1) ∧
    ((Finset.univ.filter (fun w : Fin n => adj u w = true ∧ w ≠ v)).sum (fun w => u1 (c w)) = -(k : ℤ) * u1 (c u) - u1 (c v)) ∧
    ((Finset.univ.filter (fun w : Fin n => adj u w = true ∧ w ≠ v)).sum (fun w => u2 (c w)) = -(k : ℤ) * u2 (c u) - u2 (c v))) ∧
(∀ k : ℤ, 1 ≤ k → k ≤ 7 → k * k - 4 * (2 * k - 1) < 0 ∧ ∀ mu : ℤ, 4 * (mu * mu + k * mu + (2 * k - 1)) = (2 * mu + k) * (2 * mu + k) + (8 * k - 4 - k * k) ∧ 0 < 4 * (mu * mu + k * mu + (2 * k - 1))) ∧
(∀ k : ℤ, 8 ≤ k → 0 < k * k - 4 * (2 * k - 1))) := by
  intro u1 u2
  have e1 : (1 : ZMod 3) ≠ 0 := by decide
  have e2 : (2 : ZMod 3) ≠ 0 := by decide
  have e21 : (2 : ZMod 3) ≠ 1 := by decide
  have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  have hsplit3 : ∀ a b : ZMod 3, a ≠ b → a = b + 1 ∨ a = b + 2 := by decide
  have s1 : ∑ j : ZMod 3, u1 j = 0 := by
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [u1, e1, e2, e21, ↓reduceIte]
    norm_num
  have s2 : ∑ j : ZMod 3, u2 j = 0 := by
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [u2, e1, e2, e21, ↓reduceIte]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · intro n k adj c hprop hk u v huv
    have hk' : ∀ (u : Fin n) (a : ZMod 3), a ≠ c u → (Finset.univ.filter (fun w : Fin n => adj u w = true ∧ c w = a)).card = k := by
      intro u a ha
      rcases hsplit3 a (c u) ha with rfl | rfl
      · exact (hk u).1
      · exact (hk u).2
    have key2 : ∀ (F : ZMod 3 → ℤ) (u : Fin n),
        (Finset.univ.filter (fun w : Fin n => adj u w = true)).sum (fun w => F (c w)) = (k : ℤ) * (∑ j, F j - F (c u)) := by
      intro F u
      have hcard : ∀ j : ZMod 3, ((Finset.univ.filter (fun w : Fin n => adj u w = true)).filter (fun w => c w = j)).card = if j = c u then 0 else k := by
        intro j
        split_ifs with hj
        · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro w hw hcw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
          exact hprop u w hw (hcw.trans hj)
        · rw [Finset.filter_filter]; exact hk' u j hj
      have hinner : ∀ j : ZMod 3, ∑ i ∈ (Finset.univ.filter (fun w : Fin n => adj u w = true)).filter (fun w => c w = j), F (c i) = (((if j = c u then 0 else k : ℕ)) : ℤ) * F j := by
        intro j
        rw [Finset.sum_congr rfl (g := fun _ => F j) (fun i hi => by rw [(Finset.mem_filter.mp hi).2]), Finset.sum_const, nsmul_eq_mul, hcard j]
      have hfib := Finset.sum_fiberwise (Finset.univ.filter (fun w : Fin n => adj u w = true)) c (fun w => F (c w))
      rw [← hfib]
      simp only [hinner]
      have hsp : ∀ j : ZMod 3, (((if j = c u then 0 else k : ℕ)) : ℤ) * F j = (k : ℤ) * F j - (if c u = j then (k : ℤ) * F j else 0) := by
        intro j
        by_cases hj : j = c u
        · subst hj; simp
        · rw [if_neg hj, if_neg (Ne.symm hj)]; ring
      simp only [hsp, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum]
      ring
    have herase : Finset.univ.filter (fun w : Fin n => adj u w = true ∧ w ≠ v) = (Finset.univ.filter (fun w : Fin n => adj u w = true)).erase v := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      tauto
    have hv : v ∈ Finset.univ.filter (fun w : Fin n => adj u w = true) := by simp [huv]
    have hcardN : ((Finset.univ.filter (fun w : Fin n => adj u w = true)).card : ℤ) = 2 * k := by
      have h := key2 (fun _ => (1 : ℤ)) u
      simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one, Nat.cast_ofNat] at h
      linear_combination h
    refine ⟨?_, ?_, ?_⟩
    · rw [herase, Finset.card_erase_of_mem hv, Nat.cast_sub (Finset.card_pos.mpr ⟨v, hv⟩), hcardN]
      push_cast
      ring
    · rw [herase, Finset.sum_erase_eq_sub hv, key2 u1 u, s1]
      ring
    · rw [herase, Finset.sum_erase_eq_sub hv, key2 u2 u, s2]
      ring
  · intro k hk1 hk7
    have hneg : k * k - 4 * (2 * k - 1) < 0 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hk1) (sub_nonneg.2 hk7)]
    refine ⟨hneg, fun mu => ⟨by ring, by nlinarith [sq_nonneg (2 * mu + k)]⟩⟩
  · intro k hk8
    nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ k) (sub_nonneg.2 hk8)]

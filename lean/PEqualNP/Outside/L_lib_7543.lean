import Mathlib

theorem PEqualNP.Outside.L_lib_7543 :
    ∀ (c : ℕ) (p : ℚ), 1 ≤ c → 0 ≤ p → 3 * p ≤ 1 →
      let num : ℚ := (1 - p) ^ (c - 1) - (1 - 2 * p) ^ (c - 1)
      let den : ℚ := 3 * (1 - p) ^ c - 3 * (1 - 2 * p) ^ c + (1 - 3 * p) ^ c
      0 ≤ num ∧ 0 < den ∧
      den - 2 * num = (1 - 3 * p) * ((1 - p) ^ (c - 1) - (1 - 2 * p) ^ (c - 1)) +
        3 * p * (1 - 2 * p) ^ (c - 1) + (1 - 3 * p) ^ c ∧
      2 * num < den := by
  intro c p hc hp h3 num den
  have hb : 0 < 1 - 2 * p := by linarith
  have hd : 0 ≤ 1 - 3 * p := by linarith
  have hba : 1 - 2 * p ≤ 1 - p := by linarith
  have hn : 0 ≤ num :=
    sub_nonneg.mpr (pow_le_pow_left₀ hb.le hba (c - 1))
  have hc' : c - 1 + 1 = c := Nat.sub_add_cancel hc
  have expand (x : ℚ) : x ^ c = x ^ (c - 1) * x := by
    calc
      x ^ c = x ^ (c - 1 + 1) := by rw [hc']
      _ = x ^ (c - 1) * x := pow_succ x (c - 1)
  have hid : den - 2 * num = (1 - 3 * p) * num +
      3 * p * (1 - 2 * p) ^ (c - 1) + (1 - 3 * p) ^ c := by
    dsimp only [den, num]
    rw [expand (1 - p), expand (1 - 2 * p)]
    ring
  have htail : 0 < 3 * p * (1 - 2 * p) ^ (c - 1) + (1 - 3 * p) ^ c := by
    by_cases hz : p = 0
    · simp [hz]
    · have hp' : 0 < p := lt_of_le_of_ne hp (Ne.symm hz)
      exact add_pos_of_pos_of_nonneg
        (mul_pos (mul_pos (by norm_num) hp') (pow_pos hb _)) (pow_nonneg hd _)
  have hdiff : 0 < den - 2 * num := by
    rw [hid, add_assoc]
    exact add_pos_of_nonneg_of_pos (mul_nonneg hd hn) htail
  have hstrict : 2 * num < den := sub_pos.mp hdiff
  exact ⟨hn, lt_of_le_of_lt (mul_nonneg (by norm_num) hn) hstrict, hid, hstrict⟩

import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7408

private lemma firstOrder (n : ℕ) (hn : 8 ≤ n) : 24 * n + 2 < 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
      rw [pow_succ]
      omega

private lemma secondOrder (n : ℕ) (hn : 16 ≤ n) :
    20 * (3 * n + 9 * n ^ 2) + 2 < 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
      have hquad : 3 * n ≤ n ^ 2 := by
        rw [pow_two]
        exact Nat.mul_le_mul_right n (by omega)
      have hsq : (n + 1) ^ 2 ≤ 2 * n ^ 2 := by
        rw [show (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 by
          simp only [pow_two, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
          omega]
        omega
      rw [pow_succ 2 n]
      omega

private lemma scaledBinomial (k n : ℕ) (hkn : k ≤ n) :
    7 ^ n * (Finset.Icc 1 k).sum (fun j => n.choose j * 3 ^ j) ≤ 21 ^ k * 8 ^ n := by
  rw [Finset.mul_sum]
  calc
    _ ≤ (Finset.Icc 1 k).sum (fun j => 21 ^ k * (n.choose j * 7 ^ (n-j))) := by
      apply Finset.sum_le_sum
      intro j hj
      have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
      have hjn : j ≤ n := hjk.trans hkn
      have h7 : 7 ^ j * 7 ^ (n-j) = 7 ^ n := by
        rw [← pow_add, Nat.add_sub_of_le hjn]
      calc
        _ = 21 ^ j * (n.choose j * 7 ^ (n-j)) := by
          rw [← h7, show (21 : ℕ) = 7 * 3 by decide, mul_pow]
          ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hjk)
    _ = 21 ^ k * (Finset.Icc 1 k).sum (fun j => n.choose j * 7 ^ (n-j)) := by
      rw [Finset.mul_sum]
    _ ≤ 21 ^ k * (Finset.range (n+1)).sum (fun j => n.choose j * 7 ^ (n-j)) := by
      apply Nat.mul_le_mul_left
      apply Finset.sum_le_sum_of_subset
      intro j hj
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.mem_Icc.mp hj).2.trans hkn))
    _ = _ := by
      congr 1
      simpa [one_pow, Nat.mul_comm] using (add_pow (1 : ℕ) 7 n).symm

private lemma scaledAtBase (k : ℕ) (hk : 3 ≤ k) :
    2 * (3 ^ k + 1) * 21 ^ k * 8 ^ (8*k) + 2 * 7 ^ (8*k) < 14 ^ (8*k) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      rw [show 8 * (k+1) = 8*k+8 by omega, pow_add 8 (8*k) 8, pow_add 7 (8*k) 8,
        pow_add 14 (8*k) 8]
      have h3 : 3 ^ (k+1) + 1 ≤ 3 * (3 ^ k + 1) := by
        rw [pow_succ]
        omega
      have hfirst :
          2 * (3 ^ (k+1) + 1) * 21 ^ (k+1) * (8 ^ (8*k) * 8^8) ≤
            14^8 * (2 * (3^k+1) * 21^k * 8^(8*k)) := by
        calc
          _ ≤ 2 * (3 * (3^k+1)) * 21 ^ (k+1) * (8 ^ (8*k) * 8^8) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h3))
          _ = (3*21*8^8) * (2 * (3^k+1) * 21^k * 8^(8*k)) := by
            rw [pow_succ 21 k]
            ac_rfl
          _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
      have hsecond : 2 * (7 ^ (8*k) * 7^8) ≤ 14^8 * (2 * 7^(8*k)) := by
        calc
          _ = 7^8 * (2 * 7^(8*k)) := by ac_rfl
          _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
      calc
        _ ≤ 14^8 * (2 * (3^k+1) * 21^k * 8^(8*k)) + 14^8 * (2 * 7^(8*k)) :=
          Nat.add_le_add hfirst hsecond
        _ = 14^8 * (2 * (3^k+1) * 21^k * 8^(8*k) + 2 * 7^(8*k)) := (Nat.mul_add _ _ _).symm
        _ < 14^8 * 14^(8*k) := Nat.mul_lt_mul_of_pos_left ih (by decide)
        _ = _ := Nat.mul_comm _ _

private lemma scaledAboveBase (k n : ℕ) (hk : 3 ≤ k) (hn : 8*k ≤ n) :
    2 * (3 ^ k + 1) * 21 ^ k * 8 ^ n + 2 * 7 ^ n < 14 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => exact scaledAtBase k hk
  | succ n hn ih =>
      rw [pow_succ 8 n, pow_succ 7 n, pow_succ 14 n]
      calc
        _ = 8 * (2 * (3^k+1) * 21^k * 8^n) + 7 * (2 * 7^n) := by ac_rfl
        _ ≤ 14 * (2 * (3^k+1) * 21^k * 8^n) + 14 * (2 * 7^n) :=
          Nat.add_le_add (Nat.mul_le_mul_right _ (by decide)) (Nat.mul_le_mul_right _ (by decide))
        _ = 14 * (2 * (3^k+1) * 21^k * 8^n + 2 * 7^n) := (Nat.mul_add _ _ _).symm
        _ < 14 * 14^n := Nat.mul_lt_mul_of_pos_left ih (by decide)
        _ = _ := Nat.mul_comm _ _

end PEqualNP.Outside.L_lib_7408

open PEqualNP.Outside.L_lib_7408 in
theorem PEqualNP.Outside.L_lib_7408 : ∀ (k n : ℕ), 1 ≤ k → 8 * k ≤ n →
  2 * (3 ^ k + 1) * (Finset.Icc 1 k).sum (fun j => n.choose j * 3 ^ j) + 2 < 2 ^ n := by
  intro k n hk hn
  by_cases hk1 : k = 1
  · subst k
    have hset : Finset.Icc (1 : ℕ) 1 = {1} := by decide
    simp only [hset, Finset.sum_singleton, Nat.choose_one_right]
    change 8 * (n * 3) + 2 < 2 ^ n
    have h := firstOrder n (by omega)
    omega
  by_cases hk2 : k = 2
  · subst k
    have hset : Finset.Icc (1 : ℕ) 2 = {1,2} := by decide
    rw [hset, Finset.sum_insert (by decide), Finset.sum_singleton, Nat.choose_one_right]
    have hb := Nat.choose_le_pow n 2
    have h := secondOrder n (by omega)
    change 20 * (n * 3 + n.choose 2 * 9) + 2 < 2 ^ n
    omega
  have hk3 : 3 ≤ k := by omega
  have hsum := scaledBinomial k n (by omega)
  have hpow := scaledAboveBase k n hk3 hn
  have hscale : 7 ^ n * (2 * (3 ^ k + 1) * (Finset.Icc 1 k).sum
      (fun j => n.choose j * 3 ^ j) + 2) < 7 ^ n * 2 ^ n := by
    calc
      _ = 2 * (3 ^ k + 1) * (7 ^ n * (Finset.Icc 1 k).sum
          (fun j => n.choose j * 3 ^ j)) + 2 * 7 ^ n := by
        rw [Nat.mul_add]
        ac_rfl
      _ ≤ 2 * (3 ^ k + 1) * (21 ^ k * 8 ^ n) + 2 * 7 ^ n :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ hsum) _
      _ < 14 ^ n := by simpa only [Nat.mul_assoc] using hpow
      _ = _ := by rw [← mul_pow]; rfl
  exact Nat.lt_of_mul_lt_mul_left hscale

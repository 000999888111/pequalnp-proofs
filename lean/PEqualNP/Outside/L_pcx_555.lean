import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_555

private lemma le_of_sq_le_sq {a b : ℕ} (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  nlinarith

private lemma choose_mul_sub_eq (n k : ℕ) :
    n.choose k * (n - k) = n.choose (k + 1) * (k + 1) := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      have h1 := ih k
      have h2 := ih (k + 1)
      rw [Nat.choose_succ_succ, Nat.choose_succ_succ]
      by_cases hkn : k < n
      · have hs1 : n + 1 - (k + 1) = n - k := by omega
        have hs2 : n - k = (n - (k + 1)) + 1 := by omega
        rw [hs1]
        nlinarith
      · have hs1 : n + 1 - (k + 1) = 0 := by omega
        have hc1 : n.choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have hc2 : n.choose (k + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [hs1, hc1, hc2]; simp

private lemma choose_two_mul_odd (m : ℕ) :
    (m + 1) * (2 * m + 1).choose m = (2 * m + 1) * (2 * m).choose m := by
  have h1 := Nat.choose_mul_succ_eq (2 * m) m
  have hsub : 2 * m + 1 - m = m + 1 := by omega
  rw [hsub] at h1
  linarith

private lemma choose_two_mul_succ (m : ℕ) :
    (m + 1) * (2 * m + 2).choose (m + 1) = 2 * (2 * m + 1) * (2 * m).choose m := by
  have h3 : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m :=
    Nat.choose_symm_of_eq_add (by omega : 2 * m + 1 = (m + 1) + m)
  have h4 : (2 * m + 2).choose (m + 1) = (2 * m + 1).choose m + (2 * m + 1).choose (m + 1) :=
    Nat.choose_succ_succ (2 * m + 1) m
  have h5 := choose_two_mul_odd m
  rw [h4, h3]
  linarith

private lemma wallis_upper (m : ℕ) :
    (3 * m + 1) * ((2 * m).choose m) ^ 2 ≤ 16 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep := choose_two_mul_succ m
    have hmul : (m + 1) ^ 2 * (3 * (m + 1) + 1) * ((2 * (m + 1)).choose (m + 1)) ^ 2 =
        4 * (3 * m + 4) * (2 * m + 1) ^ 2 * ((2 * m).choose m) ^ 2 := by
      have hsq : ((m + 1) * (2 * m + 2).choose (m + 1)) ^ 2 =
          (2 * (2 * m + 1) * (2 * m).choose m) ^ 2 := congrArg (· ^ 2) hstep
      have heq : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [heq]
      nlinarith
    have hpoly : 4 * (3 * m + 4) * (2 * m + 1) ^ 2 ≤ 16 * (m + 1) ^ 2 * (3 * m + 1) := by
      nlinarith
    have hbound : (m + 1) ^ 2 * ((3 * (m + 1) + 1) * ((2 * (m + 1)).choose (m + 1)) ^ 2) ≤
        (m + 1) ^ 2 * 16 ^ (m + 1) := by
      calc (m + 1) ^ 2 * ((3 * (m + 1) + 1) * ((2 * (m + 1)).choose (m + 1)) ^ 2)
          = 4 * (3 * m + 4) * (2 * m + 1) ^ 2 * ((2 * m).choose m) ^ 2 := by linarith [hmul]
        _ ≤ 16 * (m + 1) ^ 2 * (3 * m + 1) * ((2 * m).choose m) ^ 2 :=
            Nat.mul_le_mul_right _ hpoly
        _ = (m + 1) ^ 2 * 16 * ((3 * m + 1) * ((2 * m).choose m) ^ 2) := by ring
        _ ≤ (m + 1) ^ 2 * 16 * 16 ^ m := Nat.mul_le_mul_left _ ih
        _ = (m + 1) ^ 2 * 16 ^ (m + 1) := by rw [pow_succ]; ring
    exact Nat.le_of_mul_le_mul_left hbound (by positivity)

private lemma wallis_lower (m : ℕ) :
    16 ^ m ≤ (4 * m + 1) * ((2 * m).choose m) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep := choose_two_mul_succ m
    have hmul : (m + 1) ^ 2 * (4 * (m + 1) + 1) * ((2 * (m + 1)).choose (m + 1)) ^ 2 =
        4 * (4 * m + 5) * (2 * m + 1) ^ 2 * ((2 * m).choose m) ^ 2 := by
      have hsq : ((m + 1) * (2 * m + 2).choose (m + 1)) ^ 2 =
          (2 * (2 * m + 1) * (2 * m).choose m) ^ 2 := congrArg (· ^ 2) hstep
      have heq : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [heq]
      nlinarith
    have hpoly : 16 * (m + 1) ^ 2 * (4 * m + 1) ≤ 4 * (4 * m + 5) * (2 * m + 1) ^ 2 := by
      nlinarith
    have hbound : (m + 1) ^ 2 * 16 ^ (m + 1) ≤
        (m + 1) ^ 2 * ((4 * (m + 1) + 1) * ((2 * (m + 1)).choose (m + 1)) ^ 2) := by
      calc (m + 1) ^ 2 * 16 ^ (m + 1)
          = (m + 1) ^ 2 * 16 * 16 ^ m := by rw [pow_succ]; ring
        _ ≤ (m + 1) ^ 2 * 16 * ((4 * m + 1) * ((2 * m).choose m) ^ 2) :=
            Nat.mul_le_mul_left _ ih
        _ = 16 * (m + 1) ^ 2 * (4 * m + 1) * ((2 * m).choose m) ^ 2 := by ring
        _ ≤ 4 * (4 * m + 5) * (2 * m + 1) ^ 2 * ((2 * m).choose m) ^ 2 :=
            Nat.mul_le_mul_right _ hpoly
        _ = (m + 1) ^ 2 * ((4 * (m + 1) + 1) * ((2 * (m + 1)).choose (m + 1)) ^ 2) := by
            linarith [hmul]
    exact Nat.le_of_mul_le_mul_left hbound (by positivity)

private lemma binom_even_bound (k h : ℕ) :
    2 ^ k * k.choose h ≤ 2 * (2 * k).choose k := by
  have hmid : k.choose h ≤ k.choose (k / 2) := Nat.choose_le_middle h k
  refine le_trans (Nat.mul_le_mul_left _ hmid) ?_
  rcases Nat.even_or_odd' k with ⟨t, rfl | rfl⟩
  · have hdiv : 2 * t / 2 = t := by omega
    rw [hdiv]
    have h1 := wallis_upper t
    have h2 := wallis_lower (2 * t)
    have hsq : (3 * t + 1) * (2 ^ (2 * t) * (2 * t).choose t) ^ 2 ≤
        (3 * t + 1) * (2 * (2 * (2 * t)).choose (2 * t)) ^ 2 := by
      have h16 : (2 ^ (2 * t)) ^ 2 = 16 ^ t := by
        rw [← pow_mul, show 2 * t * 2 = 4 * t by ring, show (16 : ℕ) = 2 ^ 4 by rfl, ← pow_mul]
      have h16_2 : 16 ^ t * 16 ^ t = 16 ^ (2 * t) := by rw [← pow_add]; congr 1; ring
      have hlin : 4 * (2 * t) + 1 ≤ 4 * (3 * t + 1) := by omega
      calc (3 * t + 1) * (2 ^ (2 * t) * (2 * t).choose t) ^ 2
          = 16 ^ t * ((3 * t + 1) * ((2 * t).choose t) ^ 2) := by rw [mul_pow, h16]; ring
        _ ≤ 16 ^ t * 16 ^ t := Nat.mul_le_mul_left _ h1
        _ = 16 ^ (2 * t) := h16_2
        _ ≤ (4 * (2 * t) + 1) * ((2 * (2 * t)).choose (2 * t)) ^ 2 := h2
        _ ≤ 4 * (3 * t + 1) * ((2 * (2 * t)).choose (2 * t)) ^ 2 :=
            Nat.mul_le_mul_right _ hlin
        _ = (3 * t + 1) * (2 * (2 * (2 * t)).choose (2 * t)) ^ 2 := by ring
    have hsq' := Nat.le_of_mul_le_mul_left hsq (by omega : 0 < 3 * t + 1)
    exact le_of_sq_le_sq hsq'
  · have hdiv : (2 * t + 1) / 2 = t := by omega
    rw [hdiv]
    have h1 := wallis_upper t
    have h2 := wallis_lower (2 * t + 1)
    have hodd := choose_two_mul_odd t
    have hsq : 4 * (t + 1) ^ 2 * (3 * t + 1) * (2 ^ (2 * t + 1) * (2 * t + 1).choose t) ^ 2 ≤
        4 * (t + 1) ^ 2 * (3 * t + 1) * (2 * (2 * (2 * t + 1)).choose (2 * t + 1)) ^ 2 := by
      have hpow : (2 ^ (2 * t + 1)) ^ 2 = 4 * 16 ^ t := by
        rw [← pow_mul, show (2 * t + 1) * 2 = 2 + 4 * t by ring, pow_add, pow_mul]
        norm_num
      have hpow2 : 16 * 16 ^ t * 16 ^ t = 16 ^ (2 * t + 1) := by
        rw [show 2 * t + 1 = t + t + 1 by omega, pow_succ, pow_add]; ring
      have hpoly : (2 * t + 1) ^ 2 * (4 * (2 * t + 1) + 1) ≤ 16 * (t + 1) ^ 2 * (3 * t + 1) := by
        nlinarith
      have hsq_odd : ((t + 1) * (2 * t + 1).choose t) ^ 2 = ((2 * t + 1) * (2 * t).choose t) ^ 2 :=
        congrArg (· ^ 2) hodd
      calc 4 * (t + 1) ^ 2 * (3 * t + 1) * (2 ^ (2 * t + 1) * (2 * t + 1).choose t) ^ 2
          = 16 * 16 ^ t * (3 * t + 1) * ((t + 1) * (2 * t + 1).choose t) ^ 2 := by
              rw [mul_pow, hpow]; ring
        _ = 16 * 16 ^ t * (2 * t + 1) ^ 2 * ((3 * t + 1) * ((2 * t).choose t) ^ 2) := by
              rw [hsq_odd]; ring
        _ ≤ 16 * 16 ^ t * (2 * t + 1) ^ 2 * 16 ^ t := Nat.mul_le_mul_left _ h1
        _ = (2 * t + 1) ^ 2 * 16 ^ (2 * t + 1) := by rw [← hpow2]; ring
        _ ≤ (2 * t + 1) ^ 2 * ((4 * (2 * t + 1) + 1) * ((2 * (2 * t + 1)).choose (2 * t + 1)) ^ 2) :=
            Nat.mul_le_mul_left _ h2
        _ = (2 * t + 1) ^ 2 * (4 * (2 * t + 1) + 1) * ((2 * (2 * t + 1)).choose (2 * t + 1)) ^ 2 := by
            ring
        _ ≤ 16 * (t + 1) ^ 2 * (3 * t + 1) * ((2 * (2 * t + 1)).choose (2 * t + 1)) ^ 2 :=
            Nat.mul_le_mul_right _ hpoly
        _ = 4 * (t + 1) ^ 2 * (3 * t + 1) * (2 * (2 * (2 * t + 1)).choose (2 * t + 1)) ^ 2 := by
            ring
    have hsq' := Nat.le_of_mul_le_mul_left hsq (by positivity)
    exact le_of_sq_le_sq hsq'

private lemma binom_odd_bound (k h : ℕ) :
    2 ^ k * (k + 1).choose h ≤ 2 * (2 * k + 1).choose k := by
  have hmid : (k + 1).choose h ≤ (k + 1).choose ((k + 1) / 2) := Nat.choose_le_middle h (k + 1)
  refine le_trans (Nat.mul_le_mul_left _ hmid) ?_
  rcases Nat.even_or_odd' k with ⟨t, rfl | rfl⟩
  · have hdiv : (2 * t + 1) / 2 = t := by omega
    rw [hdiv]
    have hA := binom_even_bound (2 * t) t
    have h1 := choose_two_mul_odd t
    have h2 := choose_two_mul_odd (2 * t)
    have hmul : (t + 1) * (2 * t + 1) * (2 ^ (2 * t) * (2 * t + 1).choose t) ≤
        (t + 1) * (2 * t + 1) * (2 * (2 * (2 * t) + 1).choose (2 * t)) := by
      have hpoly : (2 * t + 1) ^ 2 ≤ (t + 1) * (4 * t + 1) := by nlinarith
      calc (t + 1) * (2 * t + 1) * (2 ^ (2 * t) * (2 * t + 1).choose t)
          = (2 * t + 1) * 2 ^ (2 * t) * ((t + 1) * (2 * t + 1).choose t) := by ring
        _ = (2 * t + 1) ^ 2 * (2 ^ (2 * t) * (2 * t).choose t) := by rw [h1]; ring
        _ ≤ (2 * t + 1) ^ 2 * (2 * (2 * (2 * t)).choose (2 * t)) := Nat.mul_le_mul_left _ hA
        _ ≤ (t + 1) * (4 * t + 1) * (2 * (2 * (2 * t)).choose (2 * t)) :=
            Nat.mul_le_mul_right _ hpoly
        _ = 2 * (t + 1) * ((2 * (2 * t) + 1) * (2 * (2 * t)).choose (2 * t)) := by ring
        _ = 2 * (t + 1) * ((2 * t + 1) * (2 * (2 * t) + 1).choose (2 * t)) := by rw [← h2]
        _ = (t + 1) * (2 * t + 1) * (2 * (2 * (2 * t) + 1).choose (2 * t)) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)
  · have hdiv : (2 * t + 1 + 1) / 2 = t + 1 := by omega
    rw [hdiv]
    have h1 := wallis_upper (t + 1)
    have h2 := wallis_lower (2 * t + 1)
    have hodd := choose_two_mul_odd (2 * t + 1)
    have hsq : 4 * (3 * t + 4) * (4 * t + 3) ^ 2 *
        (2 ^ (2 * t + 1) * (2 * t + 1 + 1).choose (t + 1)) ^ 2 ≤
        4 * (3 * t + 4) * (4 * t + 3) ^ 2 *
        (2 * (2 * (2 * t + 1) + 1).choose (2 * t + 1)) ^ 2 := by
      have hpow : (2 ^ (2 * t + 1)) ^ 2 = 4 * 16 ^ t := by
        rw [← pow_mul, show (2 * t + 1) * 2 = 2 + 4 * t by ring, pow_add, pow_mul]
        norm_num
      have hpow2 : 16 * 16 ^ t * 16 ^ (t + 1) = 16 * 16 ^ (2 * t + 1) := by
        rw [show 2 * t + 1 = t + (t + 1) by omega, pow_add]; ring
      have heq1 : 2 * t + 1 + 1 = 2 * (t + 1) := by omega
      have heq2 : 3 * (t + 1) + 1 = 3 * t + 4 := by omega
      have heq3 : 2 * (2 * t + 1) + 1 = 4 * t + 3 := by omega
      have hsq_odd : ((2 * t + 2) * (4 * t + 3).choose (2 * t + 1)) ^ 2 =
          ((4 * t + 3) * (2 * (2 * t + 1)).choose (2 * t + 1)) ^ 2 := by
        have h' : (2 * t + 2) * (4 * t + 3).choose (2 * t + 1) =
            (4 * t + 3) * (2 * (2 * t + 1)).choose (2 * t + 1) := by
          simpa [heq3] using hodd
        exact congrArg (· ^ 2) h'
      have hpoly : (4 * (2 * t + 1) + 1) * (2 * t + 2) ^ 2 ≤ (3 * t + 4) * (4 * t + 3) ^ 2 := by
        nlinarith
      rw [heq1, heq3]
      calc 4 * (3 * t + 4) * (4 * t + 3) ^ 2 * (2 ^ (2 * t + 1) * (2 * (t + 1)).choose (t + 1)) ^ 2
          = 16 * 16 ^ t * (4 * t + 3) ^ 2 * ((3 * (t + 1) + 1) * ((2 * (t + 1)).choose (t + 1)) ^ 2) := by
              rw [mul_pow, hpow, heq2]; ring
        _ ≤ 16 * 16 ^ t * (4 * t + 3) ^ 2 * 16 ^ (t + 1) := Nat.mul_le_mul_left _ h1
        _ = 16 * (4 * t + 3) ^ 2 * 16 ^ (2 * t + 1) := by rw [show 16 * 16 ^ t * (4 * t + 3) ^ 2 * 16 ^ (t + 1) = (4 * t + 3) ^ 2 * (16 * 16 ^ t * 16 ^ (t + 1)) by ring, hpow2]; ring
        _ ≤ 16 * (4 * t + 3) ^ 2 * ((4 * (2 * t + 1) + 1) * ((2 * (2 * t + 1)).choose (2 * t + 1)) ^ 2) :=
            Nat.mul_le_mul_left _ h2
        _ = 16 * (4 * (2 * t + 1) + 1) * ((4 * t + 3) * (2 * (2 * t + 1)).choose (2 * t + 1)) ^ 2 := by
            ring
        _ = 16 * ((4 * (2 * t + 1) + 1) * (2 * t + 2) ^ 2) * ((4 * t + 3).choose (2 * t + 1)) ^ 2 := by
            rw [← hsq_odd]; ring
        _ ≤ 16 * ((3 * t + 4) * (4 * t + 3) ^ 2) * ((4 * t + 3).choose (2 * t + 1)) ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpoly)
        _ = 4 * (3 * t + 4) * (4 * t + 3) ^ 2 * (2 * (4 * t + 3).choose (2 * t + 1)) ^ 2 := by
            ring
    have hsq' := Nat.le_of_mul_le_mul_left hsq (by positivity)
    exact le_of_sq_le_sq hsq'

private lemma choose_two_mul_step_even (t : ℕ) :
    (2 * t + 2) * (2 * t + 1) * (4 * t + 4).choose (2 * t + 2) =
      4 * (4 * t + 3) * (4 * t + 1) * (4 * t).choose (2 * t) := by
  have h1 := choose_two_mul_succ (2 * t + 1)
  have h2 := choose_two_mul_succ (2 * t)
  have h3 : 2 * (2 * t + 1) + 2 = 4 * t + 4 := by omega
  have h4 : 2 * (2 * t + 1) + 1 = 4 * t + 3 := by omega
  have h5 : 2 * (2 * t + 1) = 4 * t + 2 := by omega
  have h6 : 2 * (2 * t) + 2 = 4 * t + 2 := by omega
  have h7 : 2 * (2 * t) + 1 = 4 * t + 1 := by omega
  have h8 : 2 * (2 * t) = 4 * t := by omega
  rw [h3, h4, h5] at h1
  rw [h6, h7, h8] at h2
  have hmul : (2 * t + 1) * ((2 * t + 2) * (4 * t + 4).choose (2 * t + 2)) =
      2 * (4 * t + 3) * ((2 * t + 1) * (4 * t + 2).choose (2 * t + 1)) := by
    rw [h1]; ring
  rw [h2] at hmul
  linarith

private lemma binom_pair_mid_even (t : ℕ) :
    (4 * t).choose (2 * t) ≤ 2 ^ (2 * t) * (2 * t).choose t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hL := choose_two_mul_step_even t
    have hR := choose_two_mul_succ t
    have h4 : 4 * (t + 1) = 4 * t + 4 := by omega
    have h2 : 2 * (t + 1) = 2 * t + 2 := by omega
    rw [h4, h2]
    have hmul : (2 * t + 2) * (2 * t + 1) * (4 * t + 4).choose (2 * t + 2) ≤
        (2 * t + 2) * (2 * t + 1) * (2 ^ (2 * t + 2) * (2 * t + 2).choose (t + 1)) := by
      have hpoly : 4 * (4 * t + 3) * (4 * t + 1) ≤ 16 * (2 * t + 1) ^ 2 := by nlinarith
      calc (2 * t + 2) * (2 * t + 1) * (4 * t + 4).choose (2 * t + 2)
          = 4 * (4 * t + 3) * (4 * t + 1) * (4 * t).choose (2 * t) := hL
        _ ≤ 16 * (2 * t + 1) ^ 2 * (2 ^ (2 * t) * (2 * t).choose t) :=
            Nat.mul_le_mul hpoly ih
        _ = 2 * (2 * t + 1) * 2 ^ (2 * t + 2) * (2 * (2 * t + 1) * (2 * t).choose t) := by
            rw [pow_succ, pow_succ]; ring
        _ = 2 * (2 * t + 1) * 2 ^ (2 * t + 2) * ((t + 1) * (2 * t + 2).choose (t + 1)) := by
            rw [← hR]
        _ = (2 * t + 2) * (2 * t + 1) * (2 ^ (2 * t + 2) * (2 * t + 2).choose (t + 1)) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)

private lemma binom_pair_mid_odd (t : ℕ) :
    (4 * t + 2).choose (2 * t) ≤ 2 ^ (2 * t + 1) * (2 * t + 1).choose t := by
  have hev := binom_pair_mid_even t
  have h1 : (2 * t + 2) * (2 * t + 1) * (4 * t + 2).choose (2 * t) =
      (4 * t + 2) * (4 * t + 1) * (4 * t).choose (2 * t) := by
    have ha := Nat.choose_mul_succ_eq (4 * t) (2 * t)
    have hb := Nat.choose_mul_succ_eq (4 * t + 1) (2 * t)
    have hs1 : 4 * t + 1 - 2 * t = 2 * t + 1 := by omega
    have hs2 : 4 * t + 1 + 1 - 2 * t = 2 * t + 2 := by omega
    have hs3 : 4 * t + 1 + 1 = 4 * t + 2 := by omega
    rw [hs1] at ha
    rw [hs2, hs3] at hb
    calc (2 * t + 2) * (2 * t + 1) * (4 * t + 2).choose (2 * t)
        = (2 * t + 1) * ((4 * t + 2).choose (2 * t) * (2 * t + 2)) := by ring
      _ = (2 * t + 1) * ((4 * t + 1).choose (2 * t) * (4 * t + 2)) := by rw [← hb]
      _ = (4 * t + 2) * ((4 * t + 1).choose (2 * t) * (2 * t + 1)) := by ring
      _ = (4 * t + 2) * ((4 * t).choose (2 * t) * (4 * t + 1)) := by rw [← ha]
      _ = (4 * t + 2) * (4 * t + 1) * (4 * t).choose (2 * t) := by ring
  have h2 := choose_two_mul_odd t
  have hmul : (2 * t + 2) * (2 * t + 1) * (4 * t + 2).choose (2 * t) ≤
      (2 * t + 2) * (2 * t + 1) * (2 ^ (2 * t + 1) * (2 * t + 1).choose t) := by
    have hpoly : (4 * t + 2) * (4 * t + 1) ≤ 4 * (2 * t + 1) ^ 2 := by nlinarith
    calc (2 * t + 2) * (2 * t + 1) * (4 * t + 2).choose (2 * t)
        = (4 * t + 2) * (4 * t + 1) * (4 * t).choose (2 * t) := h1
      _ ≤ 4 * (2 * t + 1) ^ 2 * (2 ^ (2 * t) * (2 * t).choose t) := Nat.mul_le_mul hpoly hev
      _ = 2 * (2 * t + 1) * 2 ^ (2 * t + 1) * ((2 * t + 1) * (2 * t).choose t) := by
          rw [pow_succ]; ring
      _ = 2 * (2 * t + 1) * 2 ^ (2 * t + 1) * ((t + 1) * (2 * t + 1).choose t) := by rw [← h2]
      _ = (2 * t + 2) * (2 * t + 1) * (2 ^ (2 * t + 1) * (2 * t + 1).choose t) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (by positivity)

private lemma binom_pair_step (m a : ℕ) (ha : 2 * a + 1 ≤ m) :
    (2 * m).choose (2 * a) * m.choose (a + 1) ≤ (2 * m).choose (2 * a + 2) * m.choose a := by
  have h1 : (2 * a + 2) * (2 * a + 1) * (2 * m).choose (2 * a + 2) =
      (2 * m - 2 * a) * (2 * m - 2 * a - 1) * (2 * m).choose (2 * a) := by
    have e1 : (2 * m).choose (2 * a) * (2 * m - 2 * a) =
        (2 * m).choose (2 * a + 1) * (2 * a + 1) := choose_mul_sub_eq (2 * m) (2 * a)
    have e2 : (2 * m).choose (2 * a + 1) * (2 * m - 2 * a - 1) =
        (2 * m).choose (2 * a + 2) * (2 * a + 2) := by
      have := choose_mul_sub_eq (2 * m) (2 * a + 1)
      have heq1 : 2 * m - (2 * a + 1) = 2 * m - 2 * a - 1 := by omega
      have heq2 : 2 * a + 1 + 1 = 2 * a + 2 := by omega
      rwa [heq1, heq2] at this
    calc (2 * a + 2) * (2 * a + 1) * (2 * m).choose (2 * a + 2)
        = (2 * a + 1) * ((2 * m).choose (2 * a + 2) * (2 * a + 2)) := by ring
      _ = (2 * a + 1) * ((2 * m).choose (2 * a + 1) * (2 * m - 2 * a - 1)) := by rw [← e2]
      _ = (2 * m - 2 * a - 1) * ((2 * m).choose (2 * a + 1) * (2 * a + 1)) := by ring
      _ = (2 * m - 2 * a - 1) * ((2 * m).choose (2 * a) * (2 * m - 2 * a)) := by rw [← e1]
      _ = (2 * m - 2 * a) * (2 * m - 2 * a - 1) * (2 * m).choose (2 * a) := by ring
  have h2 : m.choose a * (m - a) = m.choose (a + 1) * (a + 1) := choose_mul_sub_eq m a
  have hmul : (2 * a + 2) * (2 * a + 1) * (a + 1) * ((2 * m).choose (2 * a) * m.choose (a + 1)) ≤
      (2 * a + 2) * (2 * a + 1) * (a + 1) * ((2 * m).choose (2 * a + 2) * m.choose a) := by
    have hlin : (2 * a + 1) * 2 * (m - a) ≤ (2 * m - 2 * a) * (2 * m - 2 * a - 1) := by
      have hma : 2 * m - 2 * a = 2 * (m - a) := by omega
      have hle : 2 * a + 1 ≤ 2 * m - 2 * a - 1 := by omega
      rw [hma] at hle ⊢
      calc (2 * a + 1) * 2 * (m - a) = 2 * (m - a) * (2 * a + 1) := by ring
        _ ≤ 2 * (m - a) * (2 * (m - a) - 1) := Nat.mul_le_mul_left _ hle
    calc (2 * a + 2) * (2 * a + 1) * (a + 1) * ((2 * m).choose (2 * a) * m.choose (a + 1))
        = (2 * a + 2) * (2 * a + 1) * (2 * m).choose (2 * a) * (m.choose (a + 1) * (a + 1)) := by ring
      _ = (2 * a + 2) * (2 * a + 1) * (2 * m).choose (2 * a) * (m.choose a * (m - a)) := by rw [← h2]
      _ = (a + 1) * ((2 * a + 1) * 2 * (m - a)) * ((2 * m).choose (2 * a) * m.choose a) := by ring
      _ ≤ (a + 1) * ((2 * m - 2 * a) * (2 * m - 2 * a - 1)) * ((2 * m).choose (2 * a) * m.choose a) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hlin)
      _ = (a + 1) * ((2 * m - 2 * a) * (2 * m - 2 * a - 1) * (2 * m).choose (2 * a)) * m.choose a := by ring
      _ = (a + 1) * ((2 * a + 2) * (2 * a + 1) * (2 * m).choose (2 * a + 2)) * m.choose a := by rw [← h1]
      _ = (2 * a + 2) * (2 * a + 1) * (a + 1) * ((2 * m).choose (2 * a + 2) * m.choose a) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (by positivity)

private lemma binom_pair_bound (m a : ℕ) (ha : a ≤ m) :
    (2 * m).choose (2 * a) ≤ 2 ^ m * m.choose a := by
  have hmid : (2 * m).choose (2 * (m / 2)) ≤ 2 ^ m * m.choose (m / 2) := by
    rcases Nat.even_or_odd' m with ⟨t, rfl | rfl⟩
    · have : 2 * t / 2 = t := by omega
      rw [this, show 2 * (2 * t) = 4 * t by omega]
      exact binom_pair_mid_even t
    · have : (2 * t + 1) / 2 = t := by omega
      rw [this, show 2 * (2 * t + 1) = 4 * t + 2 by omega]
      exact binom_pair_mid_odd t
  have hhalf : ∀ b : ℕ, b ≤ m / 2 → (2 * m).choose (2 * b) * m.choose (m / 2) ≤
      (2 * m).choose (2 * (m / 2)) * m.choose b := by
    intro b hb
    obtain ⟨d, hd⟩ : ∃ d, b + d = m / 2 := ⟨m / 2 - b, by omega⟩
    induction d generalizing b with
    | zero =>
      have : b = m / 2 := by omega
      subst this; exact le_refl _
    | succ d ih =>
      have hb1 : b + 1 ≤ m / 2 := by omega
      have hstep := binom_pair_step m b (by omega)
      have hih := ih (b + 1) hb1 (by omega)
      have hpos : 0 < m.choose (b + 1) := Nat.choose_pos (by omega)
      have hmul : m.choose (b + 1) * ((2 * m).choose (2 * b) * m.choose (m / 2)) ≤
          m.choose (b + 1) * ((2 * m).choose (2 * (m / 2)) * m.choose b) := by
        calc m.choose (b + 1) * ((2 * m).choose (2 * b) * m.choose (m / 2))
            = ((2 * m).choose (2 * b) * m.choose (b + 1)) * m.choose (m / 2) := by ring
          _ ≤ ((2 * m).choose (2 * b + 2) * m.choose b) * m.choose (m / 2) :=
              Nat.mul_le_mul_right _ hstep
          _ = ((2 * m).choose (2 * (b + 1)) * m.choose (m / 2)) * m.choose b := by ring
          _ ≤ ((2 * m).choose (2 * (m / 2)) * m.choose (b + 1)) * m.choose b :=
              Nat.mul_le_mul_right _ hih
          _ = m.choose (b + 1) * ((2 * m).choose (2 * (m / 2)) * m.choose b) := by ring
      exact Nat.le_of_mul_le_mul_left hmul hpos
  have hcore : ∀ b : ℕ, b ≤ m / 2 → (2 * m).choose (2 * b) ≤ 2 ^ m * m.choose b := by
    intro b hb
    have hpos : 0 < m.choose (m / 2) := Nat.choose_pos (by omega)
    have hmul : m.choose (m / 2) * (2 * m).choose (2 * b) ≤
        m.choose (m / 2) * (2 ^ m * m.choose b) := by
      calc m.choose (m / 2) * (2 * m).choose (2 * b)
          = (2 * m).choose (2 * b) * m.choose (m / 2) := by ring
        _ ≤ (2 * m).choose (2 * (m / 2)) * m.choose b := hhalf b hb
        _ ≤ (2 ^ m * m.choose (m / 2)) * m.choose b := Nat.mul_le_mul_right _ hmid
        _ = m.choose (m / 2) * (2 ^ m * m.choose b) := by ring
    exact Nat.le_of_mul_le_mul_left hmul hpos
  by_cases hle : a ≤ m / 2
  · exact hcore a hle
  · have hsym1 : (2 * m).choose (2 * a) = (2 * m).choose (2 * (m - a)) :=
      Nat.choose_symm_of_eq_add (by omega : 2 * m = 2 * a + 2 * (m - a))
    have hsym2 : m.choose a = m.choose (m - a) :=
      Nat.choose_symm_of_eq_add (by omega : m = a + (m - a))
    rw [hsym1, hsym2]
    exact hcore (m - a) (by omega)

private lemma harmonic_pow_two_le (q : ℕ) :
    (∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ q), (1 : ℚ) / (j : ℚ)) ≤ (q : ℚ) + 1 := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hsplit : Finset.Icc (1 : ℕ) (2 ^ (q + 1)) =
        Finset.Icc (1 : ℕ) (2 ^ q) ∪ Finset.Icc (2 ^ q + 1 : ℕ) (2 ^ (q + 1)) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_union]
      have hpos : 1 ≤ 2 ^ q := Nat.one_le_pow q 2 (by omega)
      have hlt : 2 ^ q < 2 ^ (q + 1) := by rw [pow_succ]; omega
      omega
    have hdisj : Disjoint (Finset.Icc (1 : ℕ) (2 ^ q)) (Finset.Icc (2 ^ q + 1 : ℕ) (2 ^ (q + 1))) := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      simp only [Finset.mem_Icc] at h1 h2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have htail : (∑ j ∈ Finset.Icc (2 ^ q + 1 : ℕ) (2 ^ (q + 1)), (1 : ℚ) / (j : ℚ)) ≤ 1 := by
      have hterm : ∀ j ∈ Finset.Icc (2 ^ q + 1 : ℕ) (2 ^ (q + 1)),
          (1 : ℚ) / (j : ℚ) ≤ (1 : ℚ) / (2 ^ q : ℕ) := by
        intro j hj
        simp only [Finset.mem_Icc] at hj
        have hpos : (0 : ℚ) < (2 ^ q : ℕ) := by positivity
        exact one_div_le_one_div_of_le hpos (by exact_mod_cast (by omega : 2 ^ q ≤ j))
      calc (∑ j ∈ Finset.Icc (2 ^ q + 1 : ℕ) (2 ^ (q + 1)), (1 : ℚ) / (j : ℚ))
          ≤ ∑ _j ∈ Finset.Icc (2 ^ q + 1 : ℕ) (2 ^ (q + 1)), (1 : ℚ) / (2 ^ q : ℕ) :=
            Finset.sum_le_sum hterm
        _ = ((Finset.Icc (2 ^ q + 1 : ℕ) (2 ^ (q + 1))).card : ℚ) * ((1 : ℚ) / (2 ^ q : ℕ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = (2 ^ q : ℕ) * ((1 : ℚ) / (2 ^ q : ℕ)) := by
            congr 1
            have hc : (Finset.Icc (2 ^ q + 1 : ℕ) (2 ^ (q + 1))).card = 2 ^ q := by
              rw [Nat.card_Icc, pow_succ]; omega
            exact_mod_cast hc
        _ = 1 := by
            have hne : ((2 ^ q : ℕ) : ℚ) ≠ 0 := by positivity
            field_simp [hne]
    push_cast
    linarith

private lemma harmonic_le (q r : ℕ) (hr : r ≤ 2 ^ q) :
    (∑ j ∈ Finset.Icc (1 : ℕ) r, (1 : ℚ) / (j : ℚ)) ≤ (q : ℚ) + 1 := by
  have hsub : Finset.Icc (1 : ℕ) r ⊆ Finset.Icc (1 : ℕ) (2 ^ q) := Finset.Icc_subset_Icc_right hr
  have hle : (∑ j ∈ Finset.Icc (1 : ℕ) r, (1 : ℚ) / (j : ℚ)) ≤
      ∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ q), (1 : ℚ) / (j : ℚ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => by positivity)
  exact le_trans hle (harmonic_pow_two_le q)

private lemma greedy_set_cover_aux {α β : Type*} [Fintype β] [DecidableEq α] [DecidableEq β]
    (fam : β → Finset α) (U : Finset α)
    (hcov : ∀ x ∈ U, ∃ b : β, x ∈ fam b) :
    ∀ R : Finset α, R ⊆ U →
      ∃ (S : Finset β) (chg : α → ℚ),
        (∀ x ∈ R, ∃ b ∈ S, x ∈ fam b) ∧
        (∀ x, 0 ≤ chg x) ∧
        (∀ x, x ∉ R → chg x = 0) ∧
        (S.card : ℚ) ≤ ∑ x ∈ R, chg x ∧
        ∀ b : β, (∑ x ∈ fam b ∩ R, chg x) ≤ ∑ j ∈ Finset.Icc (1 : ℕ) (fam b ∩ R).card, (1 : ℚ) / (j : ℚ) := by
  intro R
  induction hcard : R.card using Nat.strong_induction_on generalizing R with
  | _ m ih =>
    intro hRU
    by_cases hR : R = ∅
    · subst hR
      exact ⟨∅, fun _ => 0, by simp, fun _ => le_refl _, fun _ _ => rfl, by simp, by simp⟩
    · obtain ⟨x0, hx0⟩ := Finset.nonempty_iff_ne_empty.mpr hR
      obtain ⟨b_init, hb_init⟩ := hcov x0 (hRU hx0)
      have hne_univ : (Finset.univ : Finset β).Nonempty := ⟨b_init, Finset.mem_univ _⟩
      obtain ⟨b0, _, hb0_max⟩ := Finset.exists_max_image (Finset.univ : Finset β)
        (fun b => (fam b ∩ R).card) hne_univ
      have hc_pos : 0 < (fam b0 ∩ R).card := by
        have hle := hb0_max b_init (Finset.mem_univ _)
        have hpos : 0 < (fam b_init ∩ R).card :=
          Finset.card_pos.mpr ⟨x0, Finset.mem_inter.mpr ⟨hb_init, hx0⟩⟩
        omega
      let c := (fam b0 ∩ R).card
      let R' := R \ fam b0
      have hR'_sub : R' ⊆ U := Finset.Subset.trans Finset.sdiff_subset hRU
      have hR'_card : R'.card < m := by
        rw [← hcard]
        have h1 : R'.card + (fam b0 ∩ R).card = R.card := by
          dsimp only [R']
          rw [Finset.inter_comm]
          exact Finset.card_sdiff_add_card_inter R (fam b0)
        omega
      obtain ⟨S', chg', hS'_cov, hchg'_nn, hchg'_out, hS'_card, hS'_harm⟩ :=
        ih R'.card hR'_card R' rfl hR'_sub
      let S := insert b0 S'
      let chg : α → ℚ := fun x => if x ∈ fam b0 ∩ R then (1 : ℚ) / (c : ℚ) else chg' x
      refine ⟨S, chg, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        by_cases hxb : x ∈ fam b0
        · exact ⟨b0, Finset.mem_insert_self _ _, hxb⟩
        · obtain ⟨b, hbS', hxb'⟩ := hS'_cov x (Finset.mem_sdiff.mpr ⟨hx, hxb⟩)
          exact ⟨b, Finset.mem_insert_of_mem hbS', hxb'⟩
      · intro x
        dsimp only [chg]
        split_ifs
        · positivity
        · exact hchg'_nn x
      · intro x hx
        have h1 : x ∉ fam b0 ∩ R := fun h => hx (Finset.mem_inter.mp h).2
        have h2 : x ∉ R' := fun h => hx (Finset.mem_sdiff.mp h).1
        dsimp only [chg]
        rw [if_neg h1]
        exact hchg'_out x h2
      · have hsplit : R = (fam b0 ∩ R) ∪ R' := by
          ext x; simp only [R', Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
        have hdisj : Disjoint (fam b0 ∩ R) R' := by
          rw [Finset.disjoint_left]
          intro x h1 h2
          exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
        have hsumR : (∑ x ∈ R, chg x) = 1 + ∑ x ∈ R', chg' x := by
          conv_lhs => rw [hsplit]
          rw [Finset.sum_union hdisj]
          have hs1 : (∑ x ∈ fam b0 ∩ R, chg x) = 1 := by
            have hcongr : ∀ x ∈ fam b0 ∩ R, chg x = (1 : ℚ) / (c : ℚ) := fun x hx => by
              dsimp only [chg]; rw [if_pos hx]
            rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
            have hc_ne : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by dsimp only [c]; omega)
            change (c : ℚ) * ((1 : ℚ) / (c : ℚ)) = 1
            field_simp [hc_ne]
          have hs2 : (∑ x ∈ R', chg x) = ∑ x ∈ R', chg' x := by
            apply Finset.sum_congr rfl
            intro x hx
            have hnot : x ∉ fam b0 ∩ R := fun h => (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp h).1
            dsimp only [chg]; rw [if_neg hnot]
          rw [hs1, hs2]
        rw [hsumR]
        have hcardS : (S.card : ℚ) ≤ (S'.card : ℚ) + 1 := by
          exact_mod_cast Finset.card_insert_le b0 S'
        linarith
      · intro b
        let A1 := fam b ∩ R'
        let A2 := fam b ∩ (fam b0 ∩ R)
        have hsplitA : fam b ∩ R = A1 ∪ A2 := by
          ext x
          simp only [A1, A2, R', Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
          tauto
        have hdisjA : Disjoint A1 A2 := by
          rw [Finset.disjoint_left]
          intro x h1 h2
          exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2
            (Finset.mem_inter.mp (Finset.mem_inter.mp h2).2).1
        have hcardA : (fam b ∩ R).card = A1.card + A2.card := by
          rw [hsplitA, Finset.card_union_of_disjoint hdisjA]
        have hsum1 : (∑ x ∈ A1, chg x) = ∑ x ∈ A1, chg' x := by
          apply Finset.sum_congr rfl
          intro x hx
          have hnot : x ∉ fam b0 ∩ R := fun h =>
            (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).2).2 (Finset.mem_inter.mp h).1
          dsimp only [chg]; rw [if_neg hnot]
        have hsum2 : (∑ x ∈ A2, chg x) = (A2.card : ℚ) * ((1 : ℚ) / (c : ℚ)) := by
          have hcongr : ∀ x ∈ A2, chg x = (1 : ℚ) / (c : ℚ) := fun x hx => by
            dsimp only [chg]; rw [if_pos (Finset.mem_inter.mp hx).2]
          rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
        have hr_le_c : (fam b ∩ R).card ≤ c := hb0_max b (Finset.mem_univ _)
        have htail : (A2.card : ℚ) * ((1 : ℚ) / (c : ℚ)) ≤
            ∑ j ∈ Finset.Icc (A1.card + 1) (fam b ∩ R).card, (1 : ℚ) / (j : ℚ) := by
          have hterm : ∀ j ∈ Finset.Icc (A1.card + 1) (fam b ∩ R).card,
              (1 : ℚ) / (c : ℚ) ≤ (1 : ℚ) / (j : ℚ) := by
            intro j hj
            simp only [Finset.mem_Icc] at hj
            have hpos : (0 : ℚ) < (j : ℚ) := by exact_mod_cast (by omega : 0 < j)
            exact one_div_le_one_div_of_le hpos (by exact_mod_cast (by omega : j ≤ c))
          have hcardIcc : (Finset.Icc (A1.card + 1) (fam b ∩ R).card).card = A2.card := by
            rw [Nat.card_Icc]; omega
          calc (A2.card : ℚ) * ((1 : ℚ) / (c : ℚ))
              = ∑ _j ∈ Finset.Icc (A1.card + 1) (fam b ∩ R).card, (1 : ℚ) / (c : ℚ) := by
                  rw [Finset.sum_const, nsmul_eq_mul, hcardIcc]
            _ ≤ ∑ j ∈ Finset.Icc (A1.card + 1) (fam b ∩ R).card, (1 : ℚ) / (j : ℚ) :=
                Finset.sum_le_sum hterm
        have hIcc_split : Finset.Icc (1 : ℕ) (fam b ∩ R).card =
            Finset.Icc (1 : ℕ) A1.card ∪ Finset.Icc (A1.card + 1) (fam b ∩ R).card := by
          ext j
          simp only [Finset.mem_Icc, Finset.mem_union]
          omega
        have hIcc_disj : Disjoint (Finset.Icc (1 : ℕ) A1.card)
            (Finset.Icc (A1.card + 1) (fam b ∩ R).card) := by
          rw [Finset.disjoint_left]
          intro j h1 h2
          simp only [Finset.mem_Icc] at h1 h2
          omega
        rw [hIcc_split, Finset.sum_union hIcc_disj]
        conv_lhs => rw [hsplitA]
        rw [Finset.sum_union hdisjA, hsum1, hsum2]
        linarith [hS'_harm b]

private lemma greedy_set_cover {α β : Type*} [Fintype β] [DecidableEq α] [DecidableEq β]
    (U : Finset α) (fam : β → Finset α) (w : β → ℚ) (q : ℕ) (K : ℚ)
    (hsize : ∀ b : β, (fam b).card ≤ 2 ^ q)
    (hwnn : ∀ b : β, 0 ≤ w b)
    (hfrac : ∀ x ∈ U, (1 : ℚ) ≤ ∑ b : β, if x ∈ fam b then w b else 0)
    (hsumw : (∑ b : β, w b) ≤ K) :
    ∃ S : Finset β, (∀ x ∈ U, ∃ b ∈ S, x ∈ fam b) ∧ (S.card : ℚ) ≤ ((q : ℚ) + 1) * K := by
  have hcov : ∀ x ∈ U, ∃ b : β, x ∈ fam b := by
    intro x hx
    by_contra hall
    push Not at hall
    have h0 : (∑ b : β, if x ∈ fam b then w b else (0 : ℚ)) = 0 := by
      apply Finset.sum_eq_zero
      intro b _
      simp [hall b]
    linarith [hfrac x hx]
  obtain ⟨S, chg, hScov, hchg_nn, _, hScard, hSharm⟩ :=
    greedy_set_cover_aux fam U hcov U (Finset.Subset.refl _)
  refine ⟨S, hScov, ?_⟩
  have h1 : (∑ x ∈ U, chg x) ≤ ∑ b : β, w b * (∑ x ∈ fam b ∩ U, chg x) := by
    have hrw : (∑ b : β, w b * (∑ x ∈ fam b ∩ U, chg x)) =
        ∑ x ∈ U, chg x * (∑ b : β, if x ∈ fam b then w b else 0) := by
      have hL : ∀ b : β, w b * (∑ x ∈ fam b ∩ U, chg x) =
          ∑ x ∈ U, if x ∈ fam b then w b * chg x else 0 := by
        intro b
        rw [Finset.mul_sum, ← Finset.sum_filter]
        congr 1
        ext x; simp [Finset.mem_inter, and_comm]
      simp_rw [hL]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      split_ifs <;> ring
    rw [hrw]
    apply Finset.sum_le_sum
    intro x hx
    nlinarith [hchg_nn x, hfrac x hx]
  have h2 : (∑ b : β, w b * (∑ x ∈ fam b ∩ U, chg x)) ≤ ((q : ℚ) + 1) * K := by
    have hterm : ∀ b : β, w b * (∑ x ∈ fam b ∩ U, chg x) ≤ w b * ((q : ℚ) + 1) := by
      intro b
      have hcard_le : (fam b ∩ U).card ≤ 2 ^ q :=
        le_trans (Finset.card_le_card Finset.inter_subset_left) (hsize b)
      have hh : (∑ x ∈ fam b ∩ U, chg x) ≤ (q : ℚ) + 1 :=
        le_trans (hSharm b) (harmonic_le q (fam b ∩ U).card hcard_le)
      exact mul_le_mul_of_nonneg_left hh (hwnn b)
    calc (∑ b : β, w b * (∑ x ∈ fam b ∩ U, chg x))
        ≤ ∑ b : β, w b * ((q : ℚ) + 1) := Finset.sum_le_sum (fun b _ => hterm b)
      _ = (∑ b : β, w b) * ((q : ℚ) + 1) := by rw [← Finset.sum_mul]
      _ ≤ K * ((q : ℚ) + 1) := mul_le_mul_of_nonneg_right hsumw (by positivity)
      _ = ((q : ℚ) + 1) * K := by ring
  linarith

private abbrev Port (n : ℕ) := Option (Fin n × Fin n)

open Classical in
private noncomputable def permPortSet {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (Port n) :=
  Finset.univ.filter fun z =>
    match z with
    | none => Equiv.Perm.sign σ = -1
    | some (i, j) => σ i = j

private lemma mem_permPortSet_some {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    some (i, j) ∈ permPortSet σ ↔ σ i = j := by
  simp [permPortSet]

private lemma mem_permPortSet_none {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    none ∈ permPortSet σ ↔ Equiv.Perm.sign σ = -1 := by
  simp [permPortSet]

private lemma permPortSet_inj {n : ℕ} : Function.Injective (@permPortSet n) := by
  intro σ1 σ2 h
  ext i
  have := (mem_permPortSet_some σ2 i (σ1 i)).mp (h ▸ (mem_permPortSet_some σ1 i (σ1 i)).mpr rfl)
  exact congrArg Fin.val this.symm

private lemma fold_meet_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Finset (ι → Bool)) (hmeet : ∀ x ∈ L, ∀ y ∈ L, (fun i => x i && y i) ∈ L)
    (A : Finset (ι → Bool)) (hAsub : A ⊆ L) (hAne : A.Nonempty) :
    (fun i => decide (∀ y ∈ A, y i = true)) ∈ L := by
  induction A using Finset.induction_on with
  | empty => simp at hAne
  | @insert a s has ih =>
    by_cases hs : s = ∅
    · subst hs
      have ha : a ∈ L := hAsub (Finset.mem_singleton_self a)
      have heq : (fun i => decide (∀ y ∈ insert a (∅ : Finset (ι → Bool)), y i = true)) = a := by
        ext i; simp
      rwa [heq]
    · have hsne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs
      have hssub : s ⊆ L := Finset.Subset.trans (Finset.subset_insert a s) hAsub
      have ha : a ∈ L := hAsub (Finset.mem_insert_self a s)
      have hprev := ih hssub hsne
      have heq : (fun i => decide (∀ y ∈ insert a s, y i = true)) =
          (fun i => a i && decide (∀ y ∈ s, y i = true)) := by
        ext i; cases hai : a i <;> simp [hai]
      rw [heq]
      exact hmeet a ha _ hprev

private lemma fold_join_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Finset (ι → Bool)) (hjoin : ∀ x ∈ L, ∀ y ∈ L, (fun i => x i || y i) ∈ L)
    (A : Finset (ι → Bool)) (hAsub : A ⊆ L) (hAne : A.Nonempty) :
    (fun i => decide (∃ y ∈ A, y i = true)) ∈ L := by
  induction A using Finset.induction_on with
  | empty => simp at hAne
  | @insert a s has ih =>
    by_cases hs : s = ∅
    · subst hs
      have ha : a ∈ L := hAsub (Finset.mem_singleton_self a)
      have heq : (fun i => decide (∃ y ∈ insert a (∅ : Finset (ι → Bool)), y i = true)) = a := by
        ext i; simp
      rwa [heq]
    · have hsne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs
      have hssub : s ⊆ L := Finset.Subset.trans (Finset.subset_insert a s) hAsub
      have ha : a ∈ L := hAsub (Finset.mem_insert_self a s)
      have hprev := ih hssub hsne
      have heq : (fun i => decide (∃ y ∈ insert a s, y i = true)) =
          (fun i => a i || decide (∃ y ∈ s, y i = true)) := by
        ext i; cases hai : a i <;> simp [hai]
      rw [heq]
      exact hjoin a ha _ hprev

private lemma sublattice_structure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Finset (ι → Bool)) (hne : L.Nonempty)
    (hmeet : ∀ x ∈ L, ∀ y ∈ L, (fun i => x i && y i) ∈ L)
    (hjoin : ∀ x ∈ L, ∀ y ∈ L, (fun i => x i || y i) ∈ L) :
    ∃ (P : Finset (Finset ι)) (ord : Fin P.card → Finset ι)
      (chain : Fin (P.card + 1) → (ι → Bool)),
      (∀ r : Fin P.card, ord r ∈ P) ∧
      Function.Injective ord ∧
      (∀ c ∈ P, c.Nonempty) ∧
      (∀ c1 ∈ P, ∀ c2 ∈ P, c1 ≠ c2 → Disjoint c1 c2) ∧
      L.card ≤ 2 ^ P.card ∧
      (∀ t : Fin (P.card + 1), chain t ∈ L) ∧
      (∀ t : Fin P.card, ∀ i : ι,
        (chain t.castSucc i = true → chain t.succ i = true) ∧
        ((chain t.castSucc i = false ∧ chain t.succ i = true) ↔ i ∈ ord t)) := by
  classical
  let nonConst : Finset ι :=
    Finset.univ.filter (fun i => (∃ x ∈ L, x i = false) ∧ (∃ y ∈ L, y i = true))
  let cls (i : ι) : Finset ι := nonConst.filter (fun j => ∀ x ∈ L, x j = x i)
  let P : Finset (Finset ι) := nonConst.image cls
  have hP_ne : ∀ c ∈ P, c.Nonempty := by
    intro c hc
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, fun _ _ => rfl⟩⟩
  have hP_disj : ∀ c1 ∈ P, ∀ c2 ∈ P, c1 ≠ c2 → Disjoint c1 c2 := by
    intro c1 hc1 c2 hc2 hne_c
    obtain ⟨i1, hi1, rfl⟩ := Finset.mem_image.mp hc1
    obtain ⟨i2, hi2, rfl⟩ := Finset.mem_image.mp hc2
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    apply hne_c
    have h1 := (Finset.mem_filter.mp hj1).2
    have h2 := (Finset.mem_filter.mp hj2).2
    ext k
    simp only [cls, Finset.mem_filter]
    constructor
    · rintro ⟨hk, hk1⟩; exact ⟨hk, fun x hx => (hk1 x hx).trans ((h1 x hx).symm.trans (h2 x hx))⟩
    · rintro ⟨hk, hk2⟩; exact ⟨hk, fun x hx => (hk2 x hx).trans ((h2 x hx).symm.trans (h1 x hx))⟩
  have hL_card : L.card ≤ 2 ^ P.card := by
    let toSub : (ι → Bool) → Finset (Finset ι) := fun x => P.filter (fun c => ∃ i ∈ c, x i = true)
    have hsub : L.image toSub ⊆ P.powerset := by
      intro s hs
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hs
      exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
    have hinj : Set.InjOn toSub (L : Set (ι → Bool)) := by
      intro x hx y hy hEq
      ext i
      by_cases hi : i ∈ nonConst
      · have hcP : cls i ∈ P := Finset.mem_image.mpr ⟨i, hi, rfl⟩
        have hmem := Finset.ext_iff.mp hEq (cls i)
        simp only [toSub, Finset.mem_filter, hcP, true_and] at hmem
        have hxi : x i = true ↔ ∃ j ∈ cls i, x j = true := by
          constructor
          · intro h; exact ⟨i, Finset.mem_filter.mpr ⟨hi, fun _ _ => rfl⟩, h⟩
          · rintro ⟨j, hj, hxj⟩; rw [← (Finset.mem_filter.mp hj).2 x hx]; exact hxj
        have hyi : y i = true ↔ ∃ j ∈ cls i, y j = true := by
          constructor
          · intro h; exact ⟨i, Finset.mem_filter.mpr ⟨hi, fun _ _ => rfl⟩, h⟩
          · rintro ⟨j, hj, hyj⟩; rw [← (Finset.mem_filter.mp hj).2 y hy]; exact hyj
        exact Bool.eq_iff_iff.mpr (hxi.trans (hmem.trans hyi.symm))
      · have hi' : (∀ z ∈ L, z i = true) ∨ (∀ z ∈ L, z i = false) := by
          simp only [nonConst, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          by_cases hf : ∃ z ∈ L, z i = false
          · right; intro z hz; cases hzi : z i
            · rfl
            · exact absurd ⟨hf, ⟨z, hz, hzi⟩⟩ hi
          · left; intro z hz; cases hzi : z i
            · exact absurd ⟨z, hz, hzi⟩ hf
            · rfl
        rcases hi' with hallT | hallF
        · rw [hallT x hx, hallT y hy]
        · rw [hallF x hx, hallF y hy]
    calc L.card = (L.image toSub).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ P.powerset.card := Finset.card_le_card hsub
      _ = 2 ^ P.card := Finset.card_powerset P

  let leq (c1 c2 : Finset ι) : Prop :=
    ∀ i ∈ c1, ∀ j ∈ c2, ∀ x ∈ L, x j = true → x i = true
  have hleq_refl : ∀ c ∈ P, leq c c := by
    intro c hc i hi j hj x hx hxj
    obtain ⟨i0, _, rfl⟩ := Finset.mem_image.mp hc
    have h1 := (Finset.mem_filter.mp hi).2 x hx
    have h2 := (Finset.mem_filter.mp hj).2 x hx
    rw [h1, ← h2]; exact hxj
  have hleq_trans : ∀ c1 ∈ P, ∀ c2 ∈ P, ∀ c3 ∈ P, leq c1 c2 → leq c2 c3 → leq c1 c3 := by
    intro c1 _ c2 hc2 c3 _ h12 h23 i hi k hk x hx hxk
    obtain ⟨j, hj⟩ := hP_ne c2 hc2
    exact h12 i hi j hj x hx (h23 j hj k hk x hx hxk)
  have hleq_antisymm : ∀ c1 ∈ P, ∀ c2 ∈ P, leq c1 c2 → leq c2 c1 → c1 = c2 := by
    intro c1 hc1 c2 hc2 h12 h21
    obtain ⟨i1, hi1, rfl⟩ := Finset.mem_image.mp hc1
    obtain ⟨i2, hi2, rfl⟩ := Finset.mem_image.mp hc2
    have h1m : i1 ∈ cls i1 := Finset.mem_filter.mpr ⟨hi1, fun _ _ => rfl⟩
    have h2m : i2 ∈ cls i2 := Finset.mem_filter.mpr ⟨hi2, fun _ _ => rfl⟩
    have heq12 : ∀ x ∈ L, x i1 = x i2 := by
      intro x hx
      apply Bool.eq_iff_iff.mpr
      exact ⟨h21 i2 h2m i1 h1m x hx, h12 i1 h1m i2 h2m x hx⟩
    ext k
    simp only [cls, Finset.mem_filter]
    constructor
    · rintro ⟨hk, h⟩; exact ⟨hk, fun x hx => (h x hx).trans (heq12 x hx)⟩
    · rintro ⟨hk, h⟩; exact ⟨hk, fun x hx => (h x hx).trans (heq12 x hx).symm⟩

  let bot : ι → Bool := fun i => decide (∀ y ∈ L, y i = true)
  have hbot_mem : bot ∈ L := fold_meet_mem L hmeet L (Finset.Subset.refl L) hne
  let vecOf (U : Finset (Finset ι)) : ι → Bool := fun i =>
    if i ∈ nonConst then decide (cls i ∈ U) else bot i
  have hvec_mem : ∀ U : Finset (Finset ι), U ⊆ P →
      (∀ c1 ∈ P, ∀ c2 ∈ U, leq c1 c2 → c1 ∈ U) → vecOf U ∈ L := by
    intro U hUP hdown
    by_cases hU : U = ∅
    · subst hU
      have heq : vecOf ∅ = bot := by
        ext i
        dsimp only [vecOf]
        split_ifs with hi
        · simp only [Finset.notMem_empty, decide_false]
          obtain ⟨⟨x0, hx0, hxf⟩, _⟩ := (Finset.mem_filter.mp hi).2
          symm
          simp only [bot, decide_eq_false_iff_not, not_forall]
          exact ⟨x0, hx0, by simp [hxf]⟩
        · rfl
      rw [heq]; exact hbot_mem
    ·
      let gen (c : Finset ι) : ι → Bool :=
        fun j => decide (∀ y ∈ L.filter (fun y => ∀ i ∈ c, y i = true), y j = true)
      have hgen_mem : ∀ c ∈ U, gen c ∈ L := by
        intro c hc
        have hcP := hUP hc
        obtain ⟨i0, hi0, rfl⟩ := Finset.mem_image.mp hcP
        obtain ⟨_, ⟨y0, hy0, hy0t⟩⟩ := (Finset.mem_filter.mp hi0).2
        have hfne : (L.filter (fun y => ∀ i ∈ cls i0, y i = true)).Nonempty := by
          refine ⟨y0, Finset.mem_filter.mpr ⟨hy0, fun i hi => ?_⟩⟩
          rw [(Finset.mem_filter.mp hi).2 y0 hy0]
          exact hy0t
        exact fold_meet_mem L hmeet _ (Finset.filter_subset _ _) hfne
      have hjoin_U := fold_join_mem L hjoin (U.image gen)
        (by intro v hv; obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hv; exact hgen_mem c hc)
        (Finset.Nonempty.image (Finset.nonempty_iff_ne_empty.mpr hU) gen)
      have heq : vecOf U = (fun j => decide (∃ v ∈ U.image gen, v j = true)) := by
        ext j
        apply Bool.eq_iff_iff.mpr
        simp only [Finset.mem_image, decide_eq_true_eq, exists_exists_and_eq_and]
        by_cases hj : j ∈ nonConst
        · simp only [vecOf, hj, ↓reduceIte, decide_eq_true_eq]
          constructor
          · intro hjU
            refine ⟨cls j, hjU, ?_⟩
            simp only [gen, decide_eq_true_eq, Finset.mem_filter]
            intro y ⟨_, hy⟩
            exact hy j (Finset.mem_filter.mpr ⟨hj, fun _ _ => rfl⟩)
          · rintro ⟨c, hcU, hgc⟩
            simp only [gen, decide_eq_true_eq, Finset.mem_filter] at hgc
            have hle_jc : leq (cls j) c := by
              intro i1 hi1 i2 hi2 y hy hy2
              have hyc : ∀ k ∈ c, y k = true := by
                intro k hk
                obtain ⟨i0, _, rfl⟩ := Finset.mem_image.mp (hUP hcU)
                rw [(Finset.mem_filter.mp hk).2 y hy, ← (Finset.mem_filter.mp hi2).2 y hy]
                exact hy2
              have hyj := hgc y ⟨hy, hyc⟩
              rw [(Finset.mem_filter.mp hi1).2 y hy]
              exact hyj
            exact hdown (cls j) (Finset.mem_image.mpr ⟨j, hj, rfl⟩) c hcU hle_jc
        · simp only [vecOf, hj, ↓reduceIte, bot, decide_eq_true_eq]
          have hj' : (∀ z ∈ L, z j = true) ∨ (∀ z ∈ L, z j = false) := by
            simp only [nonConst, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            by_cases hf : ∃ z ∈ L, z j = false
            · right; intro z hz; cases hzj : z j
              · rfl
              · exact absurd ⟨hf, ⟨z, hz, hzj⟩⟩ hj
            · left; intro z hz; cases hzj : z j
              · exact absurd ⟨z, hz, hzj⟩ hf
              · rfl
          rcases hj' with hallT | hallF
          · constructor
            · intro _
              obtain ⟨c0, hc0⟩ := Finset.nonempty_iff_ne_empty.mpr hU
              refine ⟨c0, hc0, ?_⟩
              simp only [gen, decide_eq_true_eq, Finset.mem_filter]
              intro y ⟨hy, _⟩
              exact hallT y hy
            · intro _ y hy
              exact hallT y hy
          · constructor
            · intro h
              obtain ⟨y0, hy0⟩ := hne
              have h1 := h y0 hy0
              rw [hallF y0 hy0] at h1
              cases h1
            · rintro ⟨c, hcU, hgc⟩
              exfalso
              obtain ⟨i0, hi0, rfl⟩ := Finset.mem_image.mp (hUP hcU)
              obtain ⟨_, ⟨y0, hy0, hy0t⟩⟩ := (Finset.mem_filter.mp hi0).2
              simp only [gen, decide_eq_true_eq, Finset.mem_filter] at hgc
              have hy0j := hgc y0 ⟨hy0, fun i hi => by rw [(Finset.mem_filter.mp hi).2 y0 hy0]; exact hy0t⟩
              rw [hallF y0 hy0] at hy0j
              cases hy0j
      rw [heq]; exact hjoin_U

  have hlinext : ∀ Q : Finset (Finset ι), Q ⊆ P →
      ∃ ord : Fin Q.card → Finset ι,
        (∀ r, ord r ∈ Q) ∧ Function.Injective ord ∧
        ∀ r1 r2 : Fin Q.card, leq (ord r1) (ord r2) → r1.1 ≤ r2.1 := by
    intro Q
    induction hQcard : Q.card using Nat.strong_induction_on generalizing Q with
    | _ m ih =>
      intro hQP
      by_cases hQ : Q = ∅
      · subst hQ
        have hm0 : m = 0 := by simpa using hQcard.symm
        subst hm0
        exact ⟨fun r => absurd r.2 (by omega), fun r => absurd r.2 (by omega),
          fun r1 _ => absurd r1.2 (by omega), fun r1 _ => absurd r1.2 (by omega)⟩
      ·
        have hmin_ex : ∃ c0 ∈ Q, ∀ c ∈ Q, leq c c0 → c = c0 := by

          obtain ⟨c0, hc0, hmin⟩ := Finset.exists_min_image Q
            (fun c0 => (Q.filter (fun c => leq c c0)).card) (Finset.nonempty_iff_ne_empty.mpr hQ)
          refine ⟨c0, hc0, fun c hc hle => ?_⟩
          have hsub : Q.filter (fun d => leq d c) ⊆ Q.filter (fun d => leq d c0) := by
            intro d hd
            simp only [Finset.mem_filter] at hd ⊢
            exact ⟨hd.1, hleq_trans d (hQP hd.1) c (hQP hc) c0 (hQP hc0) hd.2 hle⟩
          have hcard_le := hmin c hc
          have heq_set : Q.filter (fun d => leq d c) = Q.filter (fun d => leq d c0) :=
            Finset.eq_of_subset_of_card_le hsub hcard_le
          have hc0_in : c0 ∈ Q.filter (fun d => leq d c) := by
            rw [heq_set]
            exact Finset.mem_filter.mpr ⟨hc0, hleq_refl c0 (hQP hc0)⟩
          exact hleq_antisymm c (hQP hc) c0 (hQP hc0) hle (Finset.mem_filter.mp hc0_in).2
        obtain ⟨c0, hc0, hc0_min⟩ := hmin_ex
        let Q' := Q.erase c0
        have hQ'_card : Q'.card + 1 = Q.card := Finset.card_erase_add_one hc0
        obtain ⟨ord', hord'_mem, hord'_inj, hord'_ord⟩ :=
          ih Q'.card (by omega) Q' rfl (Finset.Subset.trans (Finset.erase_subset c0 Q) hQP)
        let ord : Fin m → Finset ι := fun r =>
          if hr : r.1 = 0 then c0 else ord' ⟨r.1 - 1, by omega⟩
        refine ⟨ord, ?_, ?_, ?_⟩
        · intro r
          dsimp only [ord]
          split_ifs with hr
          · exact hc0
          · exact Finset.mem_of_mem_erase (hord'_mem _)
        · intro r1 r2 hEq
          by_cases h1 : r1.1 = 0 <;> by_cases h2 : r2.1 = 0 <;> simp only [ord, h1, h2, ↓reduceDIte] at hEq
          · ext; omega
          · exfalso; exact (Finset.mem_erase.mp (hord'_mem ⟨r2.1 - 1, by omega⟩)).1 hEq.symm
          · exfalso; exact (Finset.mem_erase.mp (hord'_mem ⟨r1.1 - 1, by omega⟩)).1 hEq
          · have hsub := hord'_inj hEq
            have := congrArg Fin.val hsub
            dsimp only at this
            ext; omega
        · intro r1 r2 hle
          by_cases h1 : r1.1 = 0 <;> by_cases h2 : r2.1 = 0 <;> simp only [ord, h1, h2, ↓reduceDIte] at hle
          · omega
          · omega
          · exfalso
            have hm := hord'_mem ⟨r1.1 - 1, by omega⟩
            exact (Finset.mem_erase.mp hm).1 (hc0_min _ (Finset.mem_of_mem_erase hm) hle)
          · have hsub := hord'_ord ⟨r1.1 - 1, by omega⟩ ⟨r2.1 - 1, by omega⟩ hle
            dsimp only at hsub
            omega
  obtain ⟨ord, hord_mem, hord_inj, hord_ord⟩ := hlinext P (Finset.Subset.refl P)
  have hord_surj : ∀ c ∈ P, ∃ r : Fin P.card, ord r = c := by
    have hcard_img : (Finset.univ.image ord).card = P.card := by
      rw [Finset.card_image_of_injective _ hord_inj, Finset.card_univ, Fintype.card_fin]
    have hsub : Finset.univ.image ord ⊆ P := by
      intro c hc; obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hc; exact hord_mem r
    have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_img.symm)
    intro c hc
    rw [← heq] at hc
    obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hc
    exact ⟨r, hr⟩
  let prefU (t : Fin (P.card + 1)) : Finset (Finset ι) :=
    (Finset.univ.filter (fun r : Fin P.card => r.1 < t.1)).image ord
  let chain (t : Fin (P.card + 1)) : ι → Bool := vecOf (prefU t)
  refine ⟨P, ord, chain, hord_mem, hord_inj, hP_ne, hP_disj, hL_card, ?_, ?_⟩
  · intro t
    apply hvec_mem (prefU t)
    · intro c hc
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hc
      exact hord_mem r
    · intro c1 hc1 c2 hc2 hle
      obtain ⟨r2, hr2, rfl⟩ := Finset.mem_image.mp hc2
      obtain ⟨r1, rfl⟩ := hord_surj c1 hc1
      have hr2lt : r2.1 < t.1 := (Finset.mem_filter.mp hr2).2
      have hr1le : r1.1 ≤ r2.1 := hord_ord r1 r2 hle
      exact Finset.mem_image.mpr ⟨r1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, rfl⟩
  · intro t i
    constructor
    · intro h1
      dsimp only [chain, vecOf] at h1 ⊢
      split_ifs at h1 ⊢ with hi
      · simp only [decide_eq_true_eq, prefU, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and, Fin.val_castSucc, Fin.val_succ] at h1 ⊢
        rcases h1 with ⟨r, hr, hreq⟩
        exact ⟨r, by omega, hreq⟩
      · exact h1
    · dsimp only [chain, vecOf]
      by_cases hi : i ∈ nonConst
      · simp only [hi, ↓reduceIte, decide_eq_false_iff_not, decide_eq_true_eq, prefU,
          Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hnot, r, hr, hreq⟩
          have hrt : r = t := by
            by_contra hne_rt
            have hlt : r.1 < t.1 := by simp only [Fin.val_succ] at hr; omega
            exact hnot ⟨r, hlt, hreq⟩
          subst hrt
          rw [hreq]
          exact Finset.mem_filter.mpr ⟨hi, fun _ _ => rfl⟩
        · intro hiord
          have hcls_eq : cls i = ord t := by
            by_contra hne_c
            have hdis := hP_disj (cls i) (Finset.mem_image.mpr ⟨i, hi, rfl⟩) (ord t) (hord_mem t) hne_c
            exact Finset.disjoint_left.mp hdis (Finset.mem_filter.mpr ⟨hi, fun _ _ => rfl⟩) hiord
          refine ⟨?_, t, by simp, hcls_eq.symm⟩
          rintro ⟨r, hr, hreq⟩
          have hrt := hord_inj (hreq.trans hcls_eq)
          subst hrt
          simp only [Fin.val_castSucc] at hr
          omega
      · simp only [hi, ↓reduceIte]
        constructor
        · rintro ⟨h1, h2⟩; rw [h1] at h2; cases h2
        · intro hmem
          exfalso
          obtain ⟨i0, _, hord_eq⟩ := Finset.mem_image.mp (hord_mem t)
          rw [← hord_eq] at hmem
          exact hi (Finset.mem_filter.mp hmem).1

open Classical in
private lemma sign_orbit_perm {n : ℕ} (π : Equiv.Perm (Fin n)) (x0 : Fin n) :
    let O : Finset (Fin n) := Finset.univ.filter (fun y => ∃ k : ℕ, (π ^ k) x0 = y)
    ∃ (ρ : Equiv.Perm (Fin n)),
      (∀ y, ρ y = if y ∈ O then π y else y) ∧
      Equiv.Perm.sign ρ = (-1 : ℤˣ) ^ (O.card - 1) := by
  classical
  intro O
  have hO_inv : ∀ y, y ∈ O ↔ π y ∈ O := by
    intro y
    simp only [O, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k + 1, by rw [pow_succ']; rfl⟩
    · rintro ⟨k, hk⟩
      cases k with
      | zero =>
        obtain ⟨m, hmpos, hm⟩ : ∃ m > 0, π ^ m = 1 :=
          ⟨orderOf π, orderOf_pos π, pow_orderOf_eq_one π⟩
        refine ⟨m - 1, ?_⟩
        apply π.injective
        have : (π ^ (m - 1 + 1)) x0 = x0 := by rw [Nat.sub_add_cancel hmpos, hm]; rfl
        rw [pow_succ'] at this
        simpa [← hk] using this
      | succ k =>
        exact ⟨k, π.injective (by simpa [pow_succ'] using hk)⟩
  let f : Fin n → Fin n := fun y => if y ∈ O then π y else y
  have hf_inj : Function.Injective f := by
    intro a b hab
    by_cases ha : a ∈ O <;> by_cases hb : b ∈ O <;> simp only [f, ha, hb, ↓reduceIte] at hab
    · exact π.injective hab
    · exfalso; exact hb (hab ▸ (hO_inv a).mp ha)
    · exfalso; exact ha (hab.symm ▸ (hO_inv b).mp hb)
    · exact hab
  let ρ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hρ_apply : ∀ y, ρ y = if y ∈ O then π y else y := fun _ => rfl
  refine ⟨ρ, hρ_apply, ?_⟩

  have hper_ex : ∃ k : ℕ, 0 < k ∧ (π ^ k) x0 = x0 :=
    ⟨orderOf π, orderOf_pos π, by rw [pow_orderOf_eq_one]; rfl⟩
  let ℓ := Nat.find hper_ex
  have hℓ_pos : 0 < ℓ := (Nat.find_spec hper_ex).1
  have hℓ_eq : (π ^ ℓ) x0 = x0 := (Nat.find_spec hper_ex).2
  have hℓ_min : ∀ k : ℕ, 0 < k → k < ℓ → (π ^ k) x0 ≠ x0 :=
    fun k hk hlt heq => Nat.find_min hper_ex hlt ⟨hk, heq⟩
  have hinj_pow : ∀ a b : ℕ, a < ℓ → b < ℓ → (π ^ a) x0 = (π ^ b) x0 → a = b := by
    intro a b ha hb hEq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsub : (π ^ (b - a)) x0 = x0 := by
        apply (π ^ a).injective
        change (π ^ a * π ^ (b - a)) x0 = (π ^ a) x0
        rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hlt)]
        exact hEq.symm
      exact hℓ_min (b - a) (by omega) (by omega) hsub
    · have hsub : (π ^ (a - b)) x0 = x0 := by
        apply (π ^ b).injective
        change (π ^ b * π ^ (a - b)) x0 = (π ^ b) x0
        rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hgt)]
        exact hEq
      exact hℓ_min (a - b) (by omega) (by omega) hsub
  have hO_eq_img : O = (Finset.univ : Finset (Fin ℓ)).image (fun t => (π ^ t.1) x0) := by
    ext y
    simp only [O, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨k, rfl⟩
      refine ⟨⟨k % ℓ, Nat.mod_lt k hℓ_pos⟩, ?_⟩
      have hdiv : ∀ q : ℕ, (π ^ (q * ℓ)) x0 = x0 := by
        intro q
        induction q with
        | zero => simp
        | succ q ih =>
          rw [show (q + 1) * ℓ = ℓ + q * ℓ by ring, pow_add]
          change (π ^ ℓ) ((π ^ (q * ℓ)) x0) = x0
          rw [ih, hℓ_eq]
      have hkm : k = k % ℓ + (k / ℓ) * ℓ := by
        have := Nat.div_add_mod k ℓ; linarith
      conv_rhs => rw [hkm, pow_add]
      change (π ^ (k % ℓ)) x0 = (π ^ (k % ℓ)) ((π ^ (k / ℓ * ℓ)) x0)
      rw [hdiv]
    · rintro ⟨t, rfl⟩
      exact ⟨t.1, rfl⟩
  have hO_card : O.card = ℓ := by
    rw [hO_eq_img, Finset.card_image_of_injective]
    · simp
    · intro t1 t2 hEq; ext; exact hinj_pow t1.1 t2.1 t1.2 t2.2 hEq
  rw [hO_card]

  have hprod : ∀ m : ℕ, m < ℓ →
      ∃ τ : Equiv.Perm (Fin n),
        Equiv.Perm.sign τ = (-1 : ℤˣ) ^ m ∧
        (∀ t : ℕ, t < m → τ ((π ^ t) x0) = (π ^ (t + 1)) x0) ∧
        τ ((π ^ m) x0) = x0 ∧
        (∀ y : Fin n, (∀ t : ℕ, t ≤ m → y ≠ (π ^ t) x0) → τ y = y) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨1, by simp, fun t ht => by omega, rfl, fun _ _ => rfl⟩
    | succ m ih =>
      intro hm
      obtain ⟨τ, hτ_sign, hτ_step, hτ_end, hτ_fix⟩ := ih (by omega)
      let s := Equiv.swap ((π ^ m) x0) ((π ^ (m + 1)) x0)
      have hne_s : (π ^ m) x0 ≠ (π ^ (m + 1)) x0 :=
        fun h => by have := hinj_pow m (m + 1) (by omega) hm h; omega
      refine ⟨τ * s, ?_, ?_, ?_, ?_⟩
      · rw [map_mul, hτ_sign, Equiv.Perm.sign_swap hne_s, pow_succ]
      · intro t ht
        change τ (s ((π ^ t) x0)) = (π ^ (t + 1)) x0
        by_cases htm : t = m
        · subst htm
          have hs : s ((π ^ t) x0) = (π ^ (t + 1)) x0 := Equiv.swap_apply_left _ _
          rw [hs]
          exact hτ_fix _ (fun r hr hEq => by have := hinj_pow (t + 1) r hm (by omega) hEq; omega)
        · have hne1 : (π ^ t) x0 ≠ (π ^ m) x0 :=
            fun h => htm (hinj_pow t m (by omega) (by omega) h)
          have hne2 : (π ^ t) x0 ≠ (π ^ (m + 1)) x0 :=
            fun h => by have := hinj_pow t (m + 1) (by omega) hm h; omega
          rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
          exact hτ_step t (by omega)
      · change τ (s ((π ^ (m + 1)) x0)) = x0
        rw [Equiv.swap_apply_right]
        exact hτ_end
      · intro y hy
        change τ (s y) = y
        rw [Equiv.swap_apply_of_ne_of_ne (hy m (by omega)) (hy (m + 1) (le_refl _))]
        exact hτ_fix y (fun t ht => hy t (by omega))
  obtain ⟨τ, hτ_sign, hτ_step, hτ_end, hτ_fix⟩ := hprod (ℓ - 1) (by omega)
  have hρ_eq_τ : ρ = τ := by
    apply Equiv.ext
    intro y
    rw [hρ_apply]
    by_cases hy : y ∈ O
    · rw [if_pos hy]
      rw [hO_eq_img] at hy
      obtain ⟨⟨t, ht⟩, _, rfl⟩ := Finset.mem_image.mp hy
      by_cases hlast : t = ℓ - 1
      · subst hlast
        have hstep : π ((π ^ (ℓ - 1)) x0) = x0 := by
          have : (π ^ (ℓ - 1 + 1)) x0 = x0 := by rw [Nat.sub_add_cancel hℓ_pos]; exact hℓ_eq
          simpa [pow_succ'] using this
        rw [hstep, hτ_end]
      · have hstep : π ((π ^ t) x0) = (π ^ (t + 1)) x0 := by rw [pow_succ']; rfl
        rw [hstep, hτ_step t (by omega)]
    · rw [if_neg hy]
      symm
      apply hτ_fix y
      intro t ht hEq
      apply hy
      rw [hO_eq_img]
      exact Finset.mem_image.mpr ⟨⟨t, by omega⟩, Finset.mem_univ _, hEq.symm⟩
  rw [hρ_eq_τ, hτ_sign]

private lemma bipartite_mvc_mixing {N : ℕ} (G : Finset (Fin N × Fin N)) (w : Fin N → ℕ)
    (D S I O : Finset (Fin N))
    (hbip : ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S))
    (A B : Finset (Fin N))
    (hA : (∀ e ∈ G, e.1 ∈ A ∨ e.2 ∈ A) ∧
      (∀ Z : Finset (Fin N), (∀ e ∈ G, e.1 ∈ Z ∨ e.2 ∈ Z) → A.sum w ≤ Z.sum w) ∧
      I ⊆ A ∧ Disjoint O A)
    (hB : (∀ e ∈ G, e.1 ∈ B ∨ e.2 ∈ B) ∧
      (∀ Z : Finset (Fin N), (∀ e ∈ G, e.1 ∈ Z ∨ e.2 ∈ Z) → B.sum w ≤ Z.sum w) ∧
      I ⊆ B ∧ Disjoint O B)
    (hAD : A ∩ D = B ∩ D) :
    let Lshore : Finset (Fin N) := S \ D
    let Rshore : Finset (Fin N) := (Finset.univ \ S) \ D
    let M1 := (A ∩ D) ∪ ((A ∩ B) ∩ Lshore) ∪ ((A ∪ B) ∩ Rshore)
    let M2 := (A ∩ D) ∪ ((A ∪ B) ∩ Lshore) ∪ ((A ∩ B) ∩ Rshore)
    ((∀ e ∈ G, e.1 ∈ M1 ∨ e.2 ∈ M1) ∧
      (∀ Z : Finset (Fin N), (∀ e ∈ G, e.1 ∈ Z ∨ e.2 ∈ Z) → M1.sum w ≤ Z.sum w) ∧
      I ⊆ M1 ∧ Disjoint O M1) ∧
    ((∀ e ∈ G, e.1 ∈ M2 ∨ e.2 ∈ M2) ∧
      (∀ Z : Finset (Fin N), (∀ e ∈ G, e.1 ∈ Z ∨ e.2 ∈ Z) → M2.sum w ≤ Z.sum w) ∧
      I ⊆ M2 ∧ Disjoint O M2) := by
  classical
  intro Lshore Rshore M1 M2
  let cov (C : Finset (Fin N)) : Prop := ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
  have hmem1 : ∀ x : Fin N, x ∈ M1 ↔
      (x ∈ D ∧ x ∈ A) ∨ (x ∉ D ∧ x ∈ S ∧ x ∈ A ∧ x ∈ B) ∨ (x ∉ D ∧ x ∉ S ∧ (x ∈ A ∨ x ∈ B)) := by
    intro x
    simp only [M1, Lshore, Rshore, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
      Finset.mem_univ, true_and]
    tauto
  have hmem2 : ∀ x : Fin N, x ∈ M2 ↔
      (x ∈ D ∧ x ∈ A) ∨ (x ∉ D ∧ x ∈ S ∧ (x ∈ A ∨ x ∈ B)) ∨ (x ∉ D ∧ x ∉ S ∧ x ∈ A ∧ x ∈ B) := by
    intro x
    simp only [M2, Lshore, Rshore, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
      Finset.mem_univ, true_and]
    tauto
  have hAB_D : ∀ x ∈ D, x ∈ A ↔ x ∈ B := by
    intro x hx
    have := Finset.ext_iff.mp hAD x
    simpa [hx] using this
  have hcov1 : cov M1 := by
    intro e he
    by_cases h1 : e.1 ∈ D
    · by_cases ha : e.1 ∈ A
      · left; exact (hmem1 e.1).mpr (Or.inl ⟨h1, ha⟩)
      · have hb : e.1 ∉ B := fun h => ha ((hAB_D e.1 h1).mpr h)
        have h2A : e.2 ∈ A := (hA.1 e he).resolve_left ha
        have h2B : e.2 ∈ B := (hB.1 e he).resolve_left hb
        right
        rw [hmem1]
        by_cases h2D : e.2 ∈ D
        · exact Or.inl ⟨h2D, h2A⟩
        · by_cases h2S : e.2 ∈ S
          · exact Or.inr (Or.inl ⟨h2D, h2S, h2A, h2B⟩)
          · exact Or.inr (Or.inr ⟨h2D, h2S, Or.inl h2A⟩)
    · by_cases h2 : e.2 ∈ D
      · by_cases ha : e.2 ∈ A
        · right; exact (hmem1 e.2).mpr (Or.inl ⟨h2, ha⟩)
        · have hb : e.2 ∉ B := fun h => ha ((hAB_D e.2 h2).mpr h)
          have h1A : e.1 ∈ A := (hA.1 e he).resolve_right ha
          have h1B : e.1 ∈ B := (hB.1 e he).resolve_right hb
          left
          rw [hmem1]
          by_cases h1S : e.1 ∈ S
          · exact Or.inr (Or.inl ⟨h1, h1S, h1A, h1B⟩)
          · exact Or.inr (Or.inr ⟨h1, h1S, Or.inl h1A⟩)
      · have hS := hbip e he h1 h2
        by_cases h1S : e.1 ∈ S
        · have h2S : e.2 ∉ S := hS.mp h1S
          by_cases hboth : e.1 ∈ A ∧ e.1 ∈ B
          · left; exact (hmem1 e.1).mpr (Or.inr (Or.inl ⟨h1, h1S, hboth.1, hboth.2⟩))
          · right
            rw [hmem1]
            refine Or.inr (Or.inr ⟨h2, h2S, ?_⟩)
            by_cases ha : e.1 ∈ A
            · exact Or.inr ((hB.1 e he).resolve_left (fun hb => hboth ⟨ha, hb⟩))
            · exact Or.inl ((hA.1 e he).resolve_left ha)
        · have h2S : e.2 ∈ S := by by_contra h; exact h1S (hS.mpr h)
          by_cases hboth : e.2 ∈ A ∧ e.2 ∈ B
          · right; exact (hmem1 e.2).mpr (Or.inr (Or.inl ⟨h2, h2S, hboth.1, hboth.2⟩))
          · left
            rw [hmem1]
            refine Or.inr (Or.inr ⟨h1, h1S, ?_⟩)
            by_cases ha : e.2 ∈ A
            · exact Or.inr ((hB.1 e he).resolve_right (fun hb => hboth ⟨ha, hb⟩))
            · exact Or.inl ((hA.1 e he).resolve_right ha)
  have hcov2 : cov M2 := by
    intro e he
    by_cases h1 : e.1 ∈ D
    · by_cases ha : e.1 ∈ A
      · left; exact (hmem2 e.1).mpr (Or.inl ⟨h1, ha⟩)
      · have hb : e.1 ∉ B := fun h => ha ((hAB_D e.1 h1).mpr h)
        have h2A : e.2 ∈ A := (hA.1 e he).resolve_left ha
        have h2B : e.2 ∈ B := (hB.1 e he).resolve_left hb
        right
        rw [hmem2]
        by_cases h2D : e.2 ∈ D
        · exact Or.inl ⟨h2D, h2A⟩
        · by_cases h2S : e.2 ∈ S
          · exact Or.inr (Or.inl ⟨h2D, h2S, Or.inl h2A⟩)
          · exact Or.inr (Or.inr ⟨h2D, h2S, h2A, h2B⟩)
    · by_cases h2 : e.2 ∈ D
      · by_cases ha : e.2 ∈ A
        · right; exact (hmem2 e.2).mpr (Or.inl ⟨h2, ha⟩)
        · have hb : e.2 ∉ B := fun h => ha ((hAB_D e.2 h2).mpr h)
          have h1A : e.1 ∈ A := (hA.1 e he).resolve_right ha
          have h1B : e.1 ∈ B := (hB.1 e he).resolve_right hb
          left
          rw [hmem2]
          by_cases h1S : e.1 ∈ S
          · exact Or.inr (Or.inl ⟨h1, h1S, Or.inl h1A⟩)
          · exact Or.inr (Or.inr ⟨h1, h1S, h1A, h1B⟩)
      · have hS := hbip e he h1 h2
        by_cases h1S : e.1 ∈ S
        · have h2S : e.2 ∉ S := hS.mp h1S
          by_cases hboth : e.2 ∈ A ∧ e.2 ∈ B
          · right; exact (hmem2 e.2).mpr (Or.inr (Or.inr ⟨h2, h2S, hboth.1, hboth.2⟩))
          · left
            rw [hmem2]
            refine Or.inr (Or.inl ⟨h1, h1S, ?_⟩)
            by_cases ha : e.2 ∈ A
            · exact Or.inr ((hB.1 e he).resolve_right (fun hb => hboth ⟨ha, hb⟩))
            · exact Or.inl ((hA.1 e he).resolve_right ha)
        · have h2S : e.2 ∈ S := by by_contra h; exact h1S (hS.mpr h)
          by_cases hboth : e.1 ∈ A ∧ e.1 ∈ B
          · left; exact (hmem2 e.1).mpr (Or.inr (Or.inr ⟨h1, h1S, hboth.1, hboth.2⟩))
          · right
            rw [hmem2]
            refine Or.inr (Or.inl ⟨h2, h2S, ?_⟩)
            by_cases ha : e.1 ∈ A
            · exact Or.inr ((hB.1 e he).resolve_left (fun hb => hboth ⟨ha, hb⟩))
            · exact Or.inl ((hA.1 e he).resolve_left ha)
  have hsum_eq : M1.sum w + M2.sum w = A.sum w + B.sum w := by
    have hite : ∀ X : Finset (Fin N), X.sum w = ∑ x : Fin N, if x ∈ X then w x else 0 := by
      intro X; rw [← Finset.sum_filter]; congr 1; ext x; simp
    rw [hite M1, hite M2, hite A, hite B, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hxD : x ∈ D
    · have hAB := hAB_D x hxD
      by_cases ha : x ∈ A
      · have hb := hAB.mp ha
        simp [(hmem1 x).mpr (Or.inl ⟨hxD, ha⟩), (hmem2 x).mpr (Or.inl ⟨hxD, ha⟩), ha, hb]
      · have hb : x ∉ B := fun h => ha (hAB.mpr h)
        have h1 : x ∉ M1 := by rw [hmem1]; tauto
        have h2 : x ∉ M2 := by rw [hmem2]; tauto
        simp [h1, h2, ha, hb]
    · by_cases hxS : x ∈ S
      · by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;>
          simp [hmem1, hmem2, hxD, hxS, ha, hb, add_comm]
      · by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;>
          simp [hmem1, hmem2, hxD, hxS, ha, hb, add_comm]
  have hoptA : A.sum w ≤ M1.sum w := hA.2.1 M1 hcov1
  have hoptB : B.sum w ≤ M2.sum w := hB.2.1 M2 hcov2
  have hAB_opt : A.sum w = B.sum w := le_antisymm (hA.2.1 B hB.1) (hB.2.1 A hA.1)
  have hM1_opt : ∀ Z, cov Z → M1.sum w ≤ Z.sum w := fun Z hZ => by
    have := hA.2.1 Z hZ; omega
  have hM2_opt : ∀ Z, cov Z → M2.sum w ≤ Z.sum w := fun Z hZ => by
    have := hA.2.1 Z hZ; omega
  have hI1 : I ⊆ M1 := by
    intro x hx
    have ha := hA.2.2.1 hx
    have hb := hB.2.2.1 hx
    rw [hmem1]
    by_cases hxD : x ∈ D
    · exact Or.inl ⟨hxD, ha⟩
    · by_cases hxS : x ∈ S
      · exact Or.inr (Or.inl ⟨hxD, hxS, ha, hb⟩)
      · exact Or.inr (Or.inr ⟨hxD, hxS, Or.inl ha⟩)
  have hI2 : I ⊆ M2 := by
    intro x hx
    have ha := hA.2.2.1 hx
    have hb := hB.2.2.1 hx
    rw [hmem2]
    by_cases hxD : x ∈ D
    · exact Or.inl ⟨hxD, ha⟩
    · by_cases hxS : x ∈ S
      · exact Or.inr (Or.inl ⟨hxD, hxS, Or.inl ha⟩)
      · exact Or.inr (Or.inr ⟨hxD, hxS, ha, hb⟩)
  have hO1 : Disjoint O M1 := by
    rw [Finset.disjoint_left]
    intro x hxO hxM
    have hna := Finset.disjoint_left.mp hA.2.2.2 hxO
    have hnb := Finset.disjoint_left.mp hB.2.2.2 hxO
    rw [hmem1] at hxM; tauto
  have hO2 : Disjoint O M2 := by
    rw [Finset.disjoint_left]
    intro x hxO hxM
    have hna := Finset.disjoint_left.mp hA.2.2.2 hxO
    have hnb := Finset.disjoint_left.mp hB.2.2.2 hxO
    rw [hmem2] at hxM; tauto
  exact ⟨⟨hcov1, hM1_opt, hI1, hO1⟩, ⟨hcov2, hM2_opt, hI2, hO2⟩⟩

private lemma lower_bound_part1 (n d s : ℕ)
    (N : ℕ) (G : Finset (Fin N × Fin N)) (w : Fin N → ℕ)
    (p : Port n → Fin N) (D S I O : Finset (Fin N))
    (hD : D.card ≤ d)
    (hbip : ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S))
    (hshores : ∃ R C U T : Finset (Fin n), R.card + C.card ≤ s ∧
      ∀ i, i ∉ R → ∀ j, j ∉ C → p (some (i, j)) ∉ D →
        (p (some (i, j)) ∈ S ↔ (i ∈ U ↔ j ∈ T)))
    (hlegal : ∀ X : Finset (Port n),
      (∃ σ : Equiv.Perm (Fin n), (∀ i j, some (i, j) ∈ X ↔ σ i = j) ∧
        (none ∈ X ↔ Equiv.Perm.sign σ = -1)) ↔
      ∃ C : Finset (Fin N),
        (∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧
        (∀ B : Finset (Fin N), (∀ e ∈ G, e.1 ∈ B ∨ e.2 ∈ B) → C.sum w ≤ B.sum w) ∧
        I ⊆ C ∧ Disjoint O C ∧ ∀ z, (z ∈ X ↔ p z ∈ C)) :
    n.factorial ≤ 2 ^ (d + min ((n + 1) / 3) ((n + s + 2) / 4)) := by
  classical
  obtain ⟨R, Col, U, T, hRC_card, hRC_spec⟩ := hshores
  let cov (C : Finset (Fin N)) : Prop := ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
  let sel (C : Finset (Fin N)) : Prop :=
    cov C ∧ (∀ B : Finset (Fin N), cov B → C.sum w ≤ B.sum w) ∧ I ⊆ C ∧ Disjoint O C
  let Lshore : Finset (Fin N) := S \ D
  let Rshore : Finset (Fin N) := (Finset.univ \ S) \ D
  have hmix : ∀ A B : Finset (Fin N), sel A → sel B → A ∩ D = B ∩ D →
      let M1 := (A ∩ D) ∪ ((A ∩ B) ∩ Lshore) ∪ ((A ∪ B) ∩ Rshore)
      let M2 := (A ∩ D) ∪ ((A ∪ B) ∩ Lshore) ∪ ((A ∩ B) ∩ Rshore)
      sel M1 ∧ sel M2 := fun A B hA hB hAD =>
    bipartite_mvc_mixing G w D S I O hbip A B hA hB hAD

  have hlegal_sel : ∀ X : Finset (Port n),
      (∃ σ : Equiv.Perm (Fin n), (∀ i j, some (i, j) ∈ X ↔ σ i = j) ∧
        (none ∈ X ↔ Equiv.Perm.sign σ = -1)) ↔
      ∃ C : Finset (Fin N), sel C ∧ ∀ z, (z ∈ X ↔ p z ∈ C) := by
    intro X
    rw [hlegal X]
    constructor
    · rintro ⟨C, h1, h2, h3, h4, h5⟩; exact ⟨C, ⟨h1, h2, h3, h4⟩, h5⟩
    · rintro ⟨C, ⟨h1, h2, h3, h4⟩, h5⟩; exact ⟨C, h1, h2, h3, h4, h5⟩

  have hex_cov : ∀ σ : Equiv.Perm (Fin n),
      ∃ C : Finset (Fin N), sel C ∧ ∀ z, (z ∈ permPortSet σ ↔ p z ∈ C) := by
    intro σ
    exact (hlegal_sel (permPortSet σ)).mp ⟨σ, mem_permPortSet_some σ, mem_permPortSet_none σ⟩
  choose Cσ hCσ_sel hCσ_port using hex_cov

  let fiber (Δ : Finset (Fin N)) : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter (fun σ => Cσ σ ∩ D = Δ)
  have hpart : Fintype.card (Equiv.Perm (Fin n)) = ∑ Δ ∈ D.powerset, (fiber Δ).card := by
    rw [← Finset.card_univ, ← Finset.card_biUnion]
    · congr 1
      ext σ
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_powerset, fiber,
        Finset.mem_filter, true_and, true_iff]
      exact ⟨Cσ σ ∩ D, Finset.inter_subset_right, rfl⟩
    · intro Δ1 _ Δ2 _ hne
      change Disjoint (fiber Δ1) (fiber Δ2)
      rw [Finset.disjoint_left]
      intro σ h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

  let Bexp := min ((n + 1) / 3) ((n + s + 2) / 4)
  have hfiber_le : ∀ Δ ∈ D.powerset, (fiber Δ).card ≤ 2 ^ Bexp := by
    intro Δ _
    by_cases hF : fiber Δ = ∅
    · rw [hF, Finset.card_empty]; exact Nat.zero_le _
    ·
      let Ffull : Finset (Equiv.Perm (Fin n)) :=
        Finset.univ.filter (fun σ => ∃ C, sel C ∧ C ∩ D = Δ ∧ ∀ z, z ∈ permPortSet σ ↔ p z ∈ C)
      have hF_sub : fiber Δ ⊆ Ffull := by
        intro σ hσ
        simp only [fiber, Ffull, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        exact ⟨Cσ σ, hCσ_sel σ, hσ, hCσ_port σ⟩
      have hFfull_ne : Ffull.Nonempty := (Finset.nonempty_iff_ne_empty.mpr hF).mono hF_sub

      have hexF : ∀ σ ∈ Ffull, ∃ C, sel C ∧ C ∩ D = Δ ∧ ∀ z, z ∈ permPortSet σ ↔ p z ∈ C :=
        fun σ hσ => (Finset.mem_filter.mp hσ).2

      have hmix_perm : ∀ σ1 ∈ Ffull, ∀ σ2 ∈ Ffull,
          ∃ τ1 ∈ Ffull, ∃ τ2 ∈ Ffull,
            (∀ z, p z ∈ D → (z ∈ permPortSet τ1 ↔ z ∈ permPortSet σ1) ∧ (z ∈ permPortSet τ2 ↔ z ∈ permPortSet σ1)) ∧
            (∀ z, p z ∈ Lshore →
              (z ∈ permPortSet τ1 ↔ z ∈ permPortSet σ1 ∧ z ∈ permPortSet σ2) ∧
              (z ∈ permPortSet τ2 ↔ z ∈ permPortSet σ1 ∨ z ∈ permPortSet σ2)) ∧
            (∀ z, p z ∈ Rshore →
              (z ∈ permPortSet τ1 ↔ z ∈ permPortSet σ1 ∨ z ∈ permPortSet σ2) ∧
              (z ∈ permPortSet τ2 ↔ z ∈ permPortSet σ1 ∧ z ∈ permPortSet σ2)) := by
        intro σ1 hσ1 σ2 hσ2
        obtain ⟨A, hAsel, hAD, hAport⟩ := hexF σ1 hσ1
        obtain ⟨B, hBsel, hBD, hBport⟩ := hexF σ2 hσ2
        obtain ⟨hM1, hM2⟩ := hmix A B hAsel hBsel (hAD.trans hBD.symm)
        let M1 := (A ∩ D) ∪ ((A ∩ B) ∩ Lshore) ∪ ((A ∪ B) ∩ Rshore)
        let M2 := (A ∩ D) ∪ ((A ∪ B) ∩ Lshore) ∪ ((A ∩ B) ∩ Rshore)
        have hM1_leg := (hlegal_sel (Finset.univ.filter fun z => p z ∈ M1)).mpr
          ⟨M1, hM1, fun z => by simp⟩
        have hM2_leg := (hlegal_sel (Finset.univ.filter fun z => p z ∈ M2)).mpr
          ⟨M2, hM2, fun z => by simp⟩
        obtain ⟨τ1, hτ1_s, hτ1_n⟩ := hM1_leg
        obtain ⟨τ2, hτ2_s, hτ2_n⟩ := hM2_leg
        have hτ1_port : ∀ z, z ∈ permPortSet τ1 ↔ p z ∈ M1 := by
          intro z
          cases z with
          | none =>
            rw [mem_permPortSet_none, ← hτ1_n]; simp
          | some ij =>
            rw [mem_permPortSet_some, ← hτ1_s ij.1 ij.2]; simp
        have hτ2_port : ∀ z, z ∈ permPortSet τ2 ↔ p z ∈ M2 := by
          intro z
          cases z with
          | none =>
            rw [mem_permPortSet_none, ← hτ2_n]; simp
          | some ij =>
            rw [mem_permPortSet_some, ← hτ2_s ij.1 ij.2]; simp
        have hM1D : M1 ∩ D = Δ := by
          rw [← hAD]; ext x
          by_cases hxD : x ∈ D <;> simp [M1, Lshore, Rshore, hxD]
        have hM2D : M2 ∩ D = Δ := by
          rw [← hAD]; ext x
          by_cases hxD : x ∈ D <;> simp [M2, Lshore, Rshore, hxD]
        refine ⟨τ1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, M1, hM1, hM1D, hτ1_port⟩,
                τ2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, M2, hM2, hM2D, hτ2_port⟩,
                ?_, ?_, ?_⟩
        · intro z hzD
          rw [hτ1_port, hτ2_port, hAport]
          simp only [M1, M2, Lshore, Rshore, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
            Finset.mem_univ, true_and, hzD, not_true_eq_false, and_false, or_false, and_true]
        · intro z hzL
          have hzD : p z ∉ D := (Finset.mem_sdiff.mp hzL).2
          have hzR : p z ∉ Rshore := fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).2
            (Finset.mem_sdiff.mp hzL).1
          rw [hτ1_port, hτ2_port, hAport, hBport]
          simp only [M1, M2, Finset.mem_union, Finset.mem_inter, hzL, hzD, hzR, and_false,
            false_or, or_false, and_true]
        · intro z hzR
          have hzD : p z ∉ D := (Finset.mem_sdiff.mp hzR).2
          have hzL : p z ∉ Lshore := fun h =>
            (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hzR).1).2 (Finset.mem_sdiff.mp h).1
          rw [hτ1_port, hτ2_port, hAport, hBport]
          simp only [M1, M2, Finset.mem_union, Finset.mem_inter, hzR, hzD, hzL, and_false,
            false_or, or_false, and_true]

      have hdiff_opp : ∀ σ1 ∈ Ffull, ∀ σ2 ∈ Ffull, ∀ i : Fin n, σ1 i ≠ σ2 i →
          (p (some (i, σ1 i)) ∈ Lshore ∧ p (some (i, σ2 i)) ∈ Rshore) ∨
          (p (some (i, σ1 i)) ∈ Rshore ∧ p (some (i, σ2 i)) ∈ Lshore) := by
        intro σ1 h1 σ2 h2 i hne
        obtain ⟨τ1, _, τ2, _, _, hL, hR⟩ := hmix_perm σ1 h1 σ2 h2
        have hnotD1 : p (some (i, σ1 i)) ∉ D := by
          intro hD1
          obtain ⟨A, _, hAD, hAp⟩ := hexF σ1 h1
          obtain ⟨B, _, hBD, hBp⟩ := hexF σ2 h2
          have hinA : p (some (i, σ1 i)) ∈ A := (hAp _).mp ((mem_permPortSet_some σ1 i (σ1 i)).mpr rfl)
          have hinB : p (some (i, σ1 i)) ∈ B := by
            have := Finset.ext_iff.mp (hAD.trans hBD.symm) (p (some (i, σ1 i)))
            exact (Finset.mem_inter.mp (this.mp (Finset.mem_inter.mpr ⟨hinA, hD1⟩))).1
          have := (mem_permPortSet_some σ2 i (σ1 i)).mp ((hBp _).mpr hinB)
          exact hne this.symm
        have hnotD2 : p (some (i, σ2 i)) ∉ D := by
          intro hD2
          obtain ⟨A, _, hAD, hAp⟩ := hexF σ1 h1
          obtain ⟨B, _, hBD, hBp⟩ := hexF σ2 h2
          have hinB : p (some (i, σ2 i)) ∈ B := (hBp _).mp ((mem_permPortSet_some σ2 i (σ2 i)).mpr rfl)
          have hinA : p (some (i, σ2 i)) ∈ A := by
            have := Finset.ext_iff.mp (hAD.trans hBD.symm) (p (some (i, σ2 i)))
            exact (Finset.mem_inter.mp (this.mpr (Finset.mem_inter.mpr ⟨hinB, hD2⟩))).1
          have := (mem_permPortSet_some σ1 i (σ2 i)).mp ((hAp _).mpr hinA)
          exact hne this
        by_cases h1S : p (some (i, σ1 i)) ∈ S
        · have h1L : p (some (i, σ1 i)) ∈ Lshore := Finset.mem_sdiff.mpr ⟨h1S, hnotD1⟩
          by_cases h2S : p (some (i, σ2 i)) ∈ S
          · exfalso
            have h2L : p (some (i, σ2 i)) ∈ Lshore := Finset.mem_sdiff.mpr ⟨h2S, hnotD2⟩
            have he1 : τ2 i = σ1 i := (mem_permPortSet_some τ2 i (σ1 i)).mp
              ((hL _ h1L).2.mpr (Or.inl ((mem_permPortSet_some σ1 i (σ1 i)).mpr rfl)))
            have he2 : τ2 i = σ2 i := (mem_permPortSet_some τ2 i (σ2 i)).mp
              ((hL _ h2L).2.mpr (Or.inr ((mem_permPortSet_some σ2 i (σ2 i)).mpr rfl)))
            exact hne (he1.symm.trans he2)
          · left; exact ⟨h1L, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h2S⟩, hnotD2⟩⟩
        · have h1R : p (some (i, σ1 i)) ∈ Rshore :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1S⟩, hnotD1⟩
          by_cases h2S : p (some (i, σ2 i)) ∈ S
          · right; exact ⟨h1R, Finset.mem_sdiff.mpr ⟨h2S, hnotD2⟩⟩
          · exfalso
            have h2R : p (some (i, σ2 i)) ∈ Rshore :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h2S⟩, hnotD2⟩
            have he1 : τ1 i = σ1 i := (mem_permPortSet_some τ1 i (σ1 i)).mp
              ((hR _ h1R).1.mpr (Or.inl ((mem_permPortSet_some σ1 i (σ1 i)).mpr rfl)))
            have he2 : τ1 i = σ2 i := (mem_permPortSet_some τ1 i (σ2 i)).mp
              ((hR _ h2R).1.mpr (Or.inr ((mem_permPortSet_some σ2 i (σ2 i)).mpr rfl)))
            exact hne (he1.symm.trans he2)

      let cntL (σ : Equiv.Perm (Fin n)) : ℕ :=
        (Finset.univ.filter fun i : Fin n => p (some (i, σ i)) ∈ Lshore).card
      obtain ⟨σmin, hσmin_mem, hσmin_le⟩ := Finset.exists_min_image Ffull cntL hFfull_ne
      obtain ⟨σmax, hσmax_mem, hσmax_ge⟩ := Finset.exists_max_image Ffull cntL hFfull_ne

      have hmin_prop : ∀ σ ∈ Ffull, ∀ i : Fin n, σ i ≠ σmin i →
          p (some (i, σmin i)) ∈ Rshore ∧ p (some (i, σ i)) ∈ Lshore := by
        intro σ hσ i hne
        rcases hdiff_opp σmin hσmin_mem σ hσ i hne.symm with ⟨hminL, hσR⟩ | ⟨hminR, hσL⟩
        · exfalso
          obtain ⟨τ1, hτ1_mem, _, _, _, hL, _⟩ := hmix_perm σmin hσmin_mem σ hσ
          have hsub : Finset.univ.filter (fun j : Fin n => p (some (j, τ1 j)) ∈ Lshore) ⊂
              Finset.univ.filter (fun j : Fin n => p (some (j, σmin j)) ∈ Lshore) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨?_, ?_⟩
            · intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
              have hm := (hL (some (j, τ1 j)) hj).1.mp ((mem_permPortSet_some τ1 j (τ1 j)).mpr rfl)
              have heq := (mem_permPortSet_some σmin j (τ1 j)).mp hm.1
              rwa [heq]
            · intro hEq
              have hi_in : i ∈ Finset.univ.filter (fun j : Fin n => p (some (j, τ1 j)) ∈ Lshore) := by
                rw [hEq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hminL⟩
              have hiL : p (some (i, τ1 i)) ∈ Lshore := (Finset.mem_filter.mp hi_in).2
              have hm := (hL (some (i, τ1 i)) hiL).1.mp ((mem_permPortSet_some τ1 i (τ1 i)).mpr rfl)
              have e1 := (mem_permPortSet_some σmin i (τ1 i)).mp hm.1
              have e2 := (mem_permPortSet_some σ i (τ1 i)).mp hm.2
              exact hne (e2.trans e1.symm)
          have hlt := Finset.card_lt_card hsub
          have hle := hσmin_le τ1 hτ1_mem
          dsimp only [cntL] at hle
          omega
        · exact ⟨hminR, hσL⟩
      have hmax_prop : ∀ σ ∈ Ffull, ∀ i : Fin n, σ i ≠ σmax i →
          p (some (i, σ i)) ∈ Rshore ∧ p (some (i, σmax i)) ∈ Lshore := by
        intro σ hσ i hne
        rcases hdiff_opp σ hσ σmax hσmax_mem i hne with ⟨hσL, hmaxR⟩ | ⟨hσR, hmaxL⟩
        · exfalso
          obtain ⟨_, _, τ2, hτ2_mem, _, hL, _⟩ := hmix_perm σ hσ σmax hσmax_mem
          have hsub : Finset.univ.filter (fun j : Fin n => p (some (j, σmax j)) ∈ Lshore) ⊂
              Finset.univ.filter (fun j : Fin n => p (some (j, τ2 j)) ∈ Lshore) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨?_, ?_⟩
            · intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
              have heq := (mem_permPortSet_some τ2 j (σmax j)).mp
                ((hL (some (j, σmax j)) hj).2.mpr (Or.inr ((mem_permPortSet_some σmax j (σmax j)).mpr rfl)))
              rwa [heq]
            · intro hEq
              have hi_in : i ∈ Finset.univ.filter (fun j : Fin n => p (some (j, τ2 j)) ∈ Lshore) := by
                have heq := (mem_permPortSet_some τ2 i (σ i)).mp
                  ((hL (some (i, σ i)) hσL).2.mpr (Or.inl ((mem_permPortSet_some σ i (σ i)).mpr rfl)))
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [heq]⟩
              rw [← hEq] at hi_in
              have hmaxL : p (some (i, σmax i)) ∈ Lshore := (Finset.mem_filter.mp hi_in).2
              exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hmaxR).1).2 (Finset.mem_sdiff.mp hmaxL).1
          have hlt := Finset.card_lt_card hsub
          have hge := hσmax_ge τ2 hτ2_mem
          dsimp only [cntL] at hge
          omega
        · exact ⟨hσR, hmaxL⟩

      have htwo_vals : ∀ σ ∈ Ffull, ∀ i : Fin n, σ i = σmin i ∨ σ i = σmax i := by
        intro σ hσ i
        by_contra hneither
        push Not at hneither
        have h1 := (hmin_prop σ hσ i hneither.1).2
        have h2 := (hmax_prop σ hσ i hneither.2).1
        exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h2).1).2 (Finset.mem_sdiff.mp h1).1

      let π : Equiv.Perm (Fin n) := σmin.symm * σmax
      have hπ_apply : ∀ i : Fin n, σmin (π i) = σmax i := fun i => σmin.apply_symm_apply (σmax i)

      have hσ_orbit_const : ∀ σ ∈ Ffull, ∀ i : Fin n, π i ≠ i →
          (σ i = σmax i ↔ σ (π i) = σmax (π i)) := by
        intro σ hσ i hπne
        have hne_i : σmin i ≠ σmax i := fun h => hπne (σmin.injective (by rw [hπ_apply, h]))
        have hne_πi : σmin (π i) ≠ σmax (π i) := fun h =>
          hπne (σmax.injective (by rwa [hπ_apply] at h)).symm
        constructor
        · intro hi
          rcases htwo_vals σ hσ (π i) with hmin | hmax
          · exfalso
            have hcol : σ (π i) = σ i := by rw [hmin, hπ_apply, hi]
            exact hπne (σ.injective hcol)
          · exact hmax
        · intro hπi
          rcases htwo_vals σ hσ i with hmin | hmax
          · exfalso

            let k := σ.symm (σmax i)
            have hk : σ k = σmax i := σ.apply_symm_apply _
            rcases htwo_vals σ hσ k with hkmin | hkmax
            · have hk_eq : k = π i := σmin.injective (by rw [← hkmin, hk, hπ_apply])
              rw [hk_eq] at hk
              exact hne_πi (by rw [← hπi, hk, hπ_apply])
            · have hk_eq : k = i := σmax.injective (hkmax.symm.trans hk)
              rw [hk_eq] at hk
              exact hne_i (hmin.symm.trans hk)
          · exact hmax

      let orb (x : Fin n) : Finset (Fin n) := Finset.univ.filter (fun y => ∃ k : ℕ, (π ^ k) x = y)
      let nonFix : Finset (Fin n) := Finset.univ.filter (fun i => π i ≠ i)
      let Orbs : Finset (Finset (Fin n)) := nonFix.image orb
      have horb_inv : ∀ x y, y ∈ orb x → π y ∈ orb x := by
        intro x y hy
        simp only [orb, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        rcases hy with ⟨k, rfl⟩
        exact ⟨k + 1, by rw [pow_succ']; rfl⟩
      have horb_eq_of_mem : ∀ x y, y ∈ orb x → orb y = orb x := by
        intro x y hy
        have hpow_orb : ∀ a b, b ∈ orb a → a ∈ orb b := by
          intro a b hb
          simp only [orb, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
          rcases hb with ⟨k, rfl⟩
          obtain ⟨m, hmpos, hm⟩ : ∃ m > 0, π ^ m = 1 := ⟨orderOf π, orderOf_pos π, pow_orderOf_eq_one π⟩
          let r := (k / m + 1) * m - k
          refine ⟨r, ?_⟩
          change (π ^ r * π ^ k) a = a
          rw [← pow_add, Nat.sub_add_cancel (by
            have := Nat.lt_div_mul_add hmpos (a := k); nlinarith)]
          rw [mul_comm, pow_mul, hm, one_pow]; rfl
        have hxy := hpow_orb x y hy
        ext z
        simp only [orb, Finset.mem_filter, Finset.mem_univ, true_and] at hy hxy ⊢
        rcases hy with ⟨k1, rfl⟩
        rcases hxy with ⟨k2, hk2⟩
        constructor
        · rintro ⟨k3, rfl⟩
          exact ⟨k3 + k1, by rw [pow_add]; rfl⟩
        · rintro ⟨k3, rfl⟩
          refine ⟨k3 + k2, ?_⟩
          rw [pow_add]
          change (π ^ k3) ((π ^ k2) ((π ^ k1) x)) = (π ^ k3) x
          rw [hk2]
      have horb_nonFix : ∀ O ∈ Orbs, ∀ y ∈ O, π y ≠ y := by
        intro O hO y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hO
        have hxne : π x ≠ x := (Finset.mem_filter.mp hx).2
        simp only [orb, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        rcases hy with ⟨k, rfl⟩
        intro heq
        apply hxne
        apply (π ^ k).injective
        change (π ^ k * π) x = (π ^ k) x
        rw [← pow_succ, pow_succ']
        exact heq
      have horb_card_ge2 : ∀ O ∈ Orbs, 2 ≤ O.card := by
        intro O hO
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hO
        have hx1 : x ∈ orb x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, rfl⟩
        have hx2 : π x ∈ orb x := horb_inv x x hx1
        have hne : x ≠ π x := ((Finset.mem_filter.mp hx).2).symm
        have hsub : ({x, π x} : Finset (Fin n)) ⊆ orb x := by
          intro y hy; simp at hy; rcases hy with rfl | rfl <;> assumption
        have hc := Finset.card_le_card hsub
        rwa [Finset.card_pair hne] at hc
      have horb_disj : ∀ O1 ∈ Orbs, ∀ O2 ∈ Orbs, O1 ≠ O2 → Disjoint O1 O2 := by
        intro O1 hO1 O2 hO2 hne
        obtain ⟨x1, _, rfl⟩ := Finset.mem_image.mp hO1
        obtain ⟨x2, _, rfl⟩ := Finset.mem_image.mp hO2
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        exact hne ((horb_eq_of_mem x1 y hy1).symm.trans (horb_eq_of_mem x2 y hy2))

      have hσ_const_O : ∀ σ ∈ Ffull, ∀ O ∈ Orbs, ∀ x ∈ O, ∀ y ∈ O,
          (σ x = σmax x ↔ σ y = σmax y) := by
        intro σ hσ O hO x hx y hy
        obtain ⟨x0, _, rfl⟩ := Finset.mem_image.mp hO
        have hEq : orb x = orb x0 := horb_eq_of_mem x0 x hx
        rw [← hEq] at hy
        obtain ⟨k, rfl⟩ := (Finset.mem_filter.mp hy).2
        clear hy
        induction k with
        | zero => rfl
        | succ k ih =>
          refine ih.trans ?_
          have hmem : (π ^ k) x ∈ orb x0 := by
            rw [← hEq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, rfl⟩
          have hne := horb_nonFix (orb x0) hO _ hmem
          simpa [pow_succ'] using hσ_orbit_const σ hσ ((π ^ k) x) hne

      let OrbitIdx := { O : Finset (Fin n) // O ∈ Orbs }
      let repO (o : OrbitIdx) : Fin n :=
        Classical.choose (Finset.card_pos.mp (by have := horb_card_ge2 o.1 o.2; omega : 0 < o.1.card))
      have hrepO_mem : ∀ o : OrbitIdx, repO o ∈ o.1 :=
        fun o => Classical.choose_spec (Finset.card_pos.mp (by have := horb_card_ge2 o.1 o.2; omega : 0 < o.1.card))
      let toBits (σ : Equiv.Perm (Fin n)) : OrbitIdx → Bool := fun o => decide (σ (repO o) = σmax (repO o))
      have htoBits_inj : Set.InjOn toBits (Ffull : Set (Equiv.Perm (Fin n))) := by
        intro σ1 h1 σ2 h2 hEq
        ext i
        by_cases hfix : π i = i
        · have heq_mm : σmin i = σmax i := by rw [← hπ_apply, hfix]
          rcases htwo_vals σ1 h1 i with e1 | e1 <;> rcases htwo_vals σ2 h2 i with e2 | e2 <;>
            simp [e1, e2, heq_mm]
        · have hiO : orb i ∈ Orbs := Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfix⟩, rfl⟩
          let o : OrbitIdx := ⟨orb i, hiO⟩
          have hb := congrFun hEq o
          simp only [toBits, decide_eq_decide] at hb
          have hi_in : i ∈ o.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, rfl⟩
          have h1i := (hσ_const_O σ1 h1 o.1 o.2 i hi_in (repO o) (hrepO_mem o))
          have h2i := (hσ_const_O σ2 h2 o.1 o.2 i hi_in (repO o) (hrepO_mem o))
          have hiff : σ1 i = σmax i ↔ σ2 i = σmax i := h1i.trans (hb.trans h2i.symm)
          rcases htwo_vals σ1 h1 i with e1 | e1 <;> rcases htwo_vals σ2 h2 i with e2 | e2
          · rw [e1, e2]
          · exfalso
            have := hiff.mpr e2
            exact hfix (σmin.injective (by rw [hπ_apply, ← this, e1]))
          · exfalso
            have := hiff.mp e1
            exact hfix (σmin.injective (by rw [hπ_apply, ← this, e2]))
          · rw [e1, e2]
      let L : Finset (OrbitIdx → Bool) := Ffull.image toBits
      have hL_card_eq : Ffull.card = L.card := (Finset.card_image_of_injOn htoBits_inj).symm
      have hL_ne : L.Nonempty := hFfull_ne.image toBits

      have hL_meet_join : (∀ x ∈ L, ∀ y ∈ L, (fun o => x o && y o) ∈ L) ∧
          (∀ x ∈ L, ∀ y ∈ L, (fun o => x o || y o) ∈ L) := by
        have hstep : ∀ σ1 ∈ Ffull, ∀ σ2 ∈ Ffull,
            ∃ τ1 ∈ Ffull, ∃ τ2 ∈ Ffull,
              toBits τ1 = (fun o => toBits σ1 o && toBits σ2 o) ∧
              toBits τ2 = (fun o => toBits σ1 o || toBits σ2 o) := by
          intro σ1 h1 σ2 h2
          obtain ⟨τ1, hτ1, τ2, hτ2, _, hL_mix, _⟩ := hmix_perm σ1 h1 σ2 h2
          refine ⟨τ1, hτ1, τ2, hτ2, ?_, ?_⟩
          · ext o
            let i := repO o
            have hi_nf : π i ≠ i := horb_nonFix o.1 o.2 i (hrepO_mem o)
            have hne_mm : σmin i ≠ σmax i := fun h => hi_nf (σmin.injective (by rw [hπ_apply, h]))
            have hmaxL : p (some (i, σmax i)) ∈ Lshore := (hmin_prop σmax hσmax_mem i hne_mm.symm).2
            simp only [toBits]
            apply Bool.eq_iff_iff.mpr
            simp only [decide_eq_true_eq, Bool.and_eq_true]
            rw [← mem_permPortSet_some τ1, (hL_mix _ hmaxL).1, mem_permPortSet_some, mem_permPortSet_some]
          · ext o
            let i := repO o
            have hi_nf : π i ≠ i := horb_nonFix o.1 o.2 i (hrepO_mem o)
            have hne_mm : σmin i ≠ σmax i := fun h => hi_nf (σmin.injective (by rw [hπ_apply, h]))
            have hmaxL : p (some (i, σmax i)) ∈ Lshore := (hmin_prop σmax hσmax_mem i hne_mm.symm).2
            simp only [toBits]
            apply Bool.eq_iff_iff.mpr
            simp only [decide_eq_true_eq, Bool.or_eq_true]
            rw [← mem_permPortSet_some τ2, (hL_mix _ hmaxL).2, mem_permPortSet_some, mem_permPortSet_some]
        constructor
        · intro x hx y hy
          obtain ⟨σ1, h1, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨σ2, h2, rfl⟩ := Finset.mem_image.mp hy
          obtain ⟨τ1, hτ1, _, _, heq1, _⟩ := hstep σ1 h1 σ2 h2
          rw [← heq1]; exact Finset.mem_image.mpr ⟨τ1, hτ1, rfl⟩
        · intro x hx y hy
          obtain ⟨σ1, h1, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨σ2, h2, rfl⟩ := Finset.mem_image.mp hy
          obtain ⟨_, _, τ2, hτ2, _, heq2⟩ := hstep σ1 h1 σ2 h2
          rw [← heq2]; exact Finset.mem_image.mpr ⟨τ2, hτ2, rfl⟩

      obtain ⟨P, ord, chain, hord_mem, hord_inj, hP_ne, hP_disj, hL_le_pow, hchain_mem, hchain_step⟩ :=
        sublattice_structure L hL_ne hL_meet_join.1 hL_meet_join.2

      have hchain_perm : ∀ t : Fin (P.card + 1), ∃ σ ∈ Ffull, toBits σ = chain t :=
        fun t => Finset.mem_image.mp (hchain_mem t)
      choose σc hσc_mem hσc_bits using hchain_perm

      have hsign_mono :
          (∀ t : Fin P.card, (Equiv.Perm.sign (σc t.castSucc) = -1) → (Equiv.Perm.sign (σc t.succ) = -1)) ∨
          (∀ t : Fin P.card, (Equiv.Perm.sign (σc t.succ) = -1) → (Equiv.Perm.sign (σc t.castSucc) = -1)) := by
        have hstep_le : ∀ t : Fin P.card,
            (p none ∈ D → (none ∈ permPortSet (σc t.castSucc) ↔ none ∈ permPortSet (σc t.succ))) ∧
            (p none ∈ Lshore → none ∈ permPortSet (σc t.castSucc) → none ∈ permPortSet (σc t.succ)) ∧
            (p none ∈ Rshore → none ∈ permPortSet (σc t.succ) → none ∈ permPortSet (σc t.castSucc)) := by
          intro t
          obtain ⟨τ1, hτ1, τ2, hτ2, hDm, hLm, hRm⟩ := hmix_perm (σc t.castSucc) (hσc_mem t.castSucc)
            (σc t.succ) (hσc_mem t.succ)

          have hτ2_eq : τ2 = σc t.succ := by
            apply htoBits_inj hτ2 (hσc_mem t.succ)
            ext o
            let i := repO o
            have hi_nf : π i ≠ i := horb_nonFix o.1 o.2 i (hrepO_mem o)
            have hne_mm : σmin i ≠ σmax i := fun h => hi_nf (σmin.injective (by rw [hπ_apply, h]))
            have hmaxL : p (some (i, σmax i)) ∈ Lshore := (hmin_prop σmax hσmax_mem i hne_mm.symm).2
            have hτ2_bit : toBits τ2 o = (toBits (σc t.castSucc) o || toBits (σc t.succ) o) := by
              simp only [toBits]
              apply Bool.eq_iff_iff.mpr
              simp only [decide_eq_true_eq, Bool.or_eq_true]
              rw [← mem_permPortSet_some τ2, (hLm _ hmaxL).2, mem_permPortSet_some, mem_permPortSet_some]
            rw [hτ2_bit, hσc_bits t.castSucc, hσc_bits t.succ]
            cases h1 : chain t.castSucc o
            · simp
            · simp [(hchain_step t o).1 h1]
          have hτ1_eq : τ1 = σc t.castSucc := by
            apply htoBits_inj hτ1 (hσc_mem t.castSucc)
            ext o
            let i := repO o
            have hi_nf : π i ≠ i := horb_nonFix o.1 o.2 i (hrepO_mem o)
            have hne_mm : σmin i ≠ σmax i := fun h => hi_nf (σmin.injective (by rw [hπ_apply, h]))
            have hmaxL : p (some (i, σmax i)) ∈ Lshore := (hmin_prop σmax hσmax_mem i hne_mm.symm).2
            have hτ1_bit : toBits τ1 o = (toBits (σc t.castSucc) o && toBits (σc t.succ) o) := by
              simp only [toBits]
              apply Bool.eq_iff_iff.mpr
              simp only [decide_eq_true_eq, Bool.and_eq_true]
              rw [← mem_permPortSet_some τ1, (hLm _ hmaxL).1, mem_permPortSet_some, mem_permPortSet_some]
            rw [hτ1_bit, hσc_bits t.castSucc, hσc_bits t.succ]
            cases h1 : chain t.castSucc o
            · simp
            · simp [(hchain_step t o).1 h1]
          subst hτ1_eq; subst hτ2_eq
          refine ⟨?_, ?_, ?_⟩
          · intro hD0
            obtain ⟨A, _, hAD, hAp⟩ := hexF (σc t.castSucc) (hσc_mem t.castSucc)
            obtain ⟨B, _, hBD, hBp⟩ := hexF (σc t.succ) (hσc_mem t.succ)
            rw [hAp, hBp]
            have := Finset.ext_iff.mp (hAD.trans hBD.symm) (p none)
            simpa [hD0] using this
          · intro hL0 hmem
            exact (hLm none hL0).2.mpr (Or.inl hmem)
          · intro hR0 hmem
            exact (hRm none hR0).1.mpr (Or.inr hmem)
        by_cases hD0 : p none ∈ D
        · left; intro t h; exact (mem_permPortSet_none _).mp ((hstep_le t).1 hD0 |>.mp ((mem_permPortSet_none _).mpr h))
        · by_cases hS0 : p none ∈ S
          · left; intro t h
            have hL0 : p none ∈ Lshore := Finset.mem_sdiff.mpr ⟨hS0, hD0⟩
            exact (mem_permPortSet_none _).mp ((hstep_le t).2.1 hL0 ((mem_permPortSet_none _).mpr h))
          · right; intro t h
            have hR0 : p none ∈ Rshore := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hS0⟩, hD0⟩
            exact (mem_permPortSet_none _).mp ((hstep_le t).2.2 hR0 ((mem_permPortSet_none _).mpr h))

      have horb_ρ : ∀ o : OrbitIdx, ∃ ρ : Equiv.Perm (Fin n),
          (∀ y, ρ y = if y ∈ o.1 then π y else y) ∧
          Equiv.Perm.sign ρ = (-1 : ℤˣ) ^ (o.1.card - 1) := by
        intro o
        have ho_eq : o.1 = Finset.univ.filter (fun y => ∃ k : ℕ, (π ^ k) (repO o) = y) := by
          obtain ⟨x0, _, hx0⟩ := Finset.mem_image.mp o.2
          have hmem := hrepO_mem o
          rw [← hx0] at hmem ⊢
          exact (horb_eq_of_mem x0 (repO o) hmem).symm
        obtain ⟨ρ, hρ1, hρ2⟩ := sign_orbit_perm π (repO o)
        rw [← ho_eq] at hρ1 hρ2
        exact ⟨ρ, hρ1, hρ2⟩
      choose ρO hρO_apply hρO_sign using horb_ρ
      have hsign_step : ∀ t : Fin P.card,
          Equiv.Perm.sign (σc t.succ) =
            Equiv.Perm.sign (σc t.castSucc) * (-1 : ℤˣ) ^ (∑ o ∈ ord t, (o.1.card - 1)) := by
        intro t

        have hcomm : ∀ o1 o2 : OrbitIdx, ρO o1 * ρO o2 = ρO o2 * ρO o1 := by
          intro o1 o2
          by_cases hEq : o1 = o2
          · subst hEq; rfl
          · have hdisj := horb_disj o1.1 o1.2 o2.1 o2.2 (fun h => hEq (Subtype.ext h))
            apply Equiv.ext; intro y
            change ρO o1 (ρO o2 y) = ρO o2 (ρO o1 y)
            rw [hρO_apply o2 y, hρO_apply o1 y]
            by_cases h1 : y ∈ o1.1
            · have h2 : y ∉ o2.1 := Finset.disjoint_left.mp hdisj h1
              have hπ1 : π y ∈ o1.1 := by
                obtain ⟨x0, _, hx0⟩ := Finset.mem_image.mp o1.2
                rw [← hx0] at h1 ⊢; exact horb_inv x0 y h1
              have hπ1n2 : π y ∉ o2.1 := Finset.disjoint_left.mp hdisj hπ1
              simp [h1, h2, hρO_apply, hπ1n2]
            · by_cases h2 : y ∈ o2.1
              · have hπ2 : π y ∈ o2.1 := by
                  obtain ⟨x0, _, hx0⟩ := Finset.mem_image.mp o2.2
                  rw [← hx0] at h2 ⊢; exact horb_inv x0 y h2
                have hπ2n1 : π y ∉ o1.1 := Finset.disjoint_right.mp hdisj hπ2
                simp [h1, h2, hρO_apply, hπ2n1]
              · simp [h1, h2, hρO_apply]

        have hprod_eval : ∀ (S0 : Finset OrbitIdx),
            ∃ τ : Equiv.Perm (Fin n),
              Equiv.Perm.sign τ = (-1 : ℤˣ) ^ (∑ o ∈ S0, (o.1.card - 1)) ∧
              ∀ y : Fin n, τ y = if ∃ o ∈ S0, y ∈ o.1 then π y else y := by
          intro S0
          induction S0 using Finset.induction_on with
          | empty => exact ⟨1, by simp, fun _ => by simp⟩
          | @insert o0 S0 ho0 ih =>
            obtain ⟨τ, hτ_s, hτ_e⟩ := ih
            refine ⟨ρO o0 * τ, ?_, ?_⟩
            · rw [map_mul, hρO_sign o0, hτ_s, Finset.sum_insert ho0, pow_add]
            · intro y
              change ρO o0 (τ y) = _
              rw [hτ_e y]
              by_cases hy0 : y ∈ o0.1
              · have hnotS : ¬ ∃ o ∈ S0, y ∈ o.1 := by
                  rintro ⟨o, ho, hyo⟩
                  have hne : o0.1 ≠ o.1 := fun h => ho0 (Subtype.ext h.symm ▸ ho)
                  exact Finset.disjoint_left.mp (horb_disj o0.1 o0.2 o.1 o.2 hne) hy0 hyo
                rw [if_neg hnotS, hρO_apply o0 y, if_pos hy0, if_pos ⟨o0, Finset.mem_insert_self _ _, hy0⟩]
              · by_cases hyS : ∃ o ∈ S0, y ∈ o.1
                · rcases hyS with ⟨o, ho, hyo⟩
                  have hne : o0.1 ≠ o.1 := fun h => ho0 (Subtype.ext h.symm ▸ ho)
                  have hπo : π y ∈ o.1 := by
                    obtain ⟨x0, _, hx0⟩ := Finset.mem_image.mp o.2
                    rw [← hx0] at hyo ⊢; exact horb_inv x0 y hyo
                  have hπnot0 : π y ∉ o0.1 := Finset.disjoint_right.mp (horb_disj o0.1 o0.2 o.1 o.2 hne) hπo
                  rw [if_pos ⟨o, ho, hyo⟩, hρO_apply o0 (π y), if_neg hπnot0,
                      if_pos ⟨o, Finset.mem_insert_of_mem ho, hyo⟩]
                · rw [if_neg hyS, hρO_apply o0 y, if_neg hy0]
                  have hnot : ¬ ∃ o ∈ insert o0 S0, y ∈ o.1 := by
                    rintro ⟨o, ho, hyo⟩
                    rcases Finset.mem_insert.mp ho with rfl | hoS
                    · exact hy0 hyo
                    · exact hyS ⟨o, hoS, hyo⟩
                  rw [if_neg hnot]
        obtain ⟨τ, hτ_s, hτ_e⟩ := hprod_eval (ord t)
        have hσ_eq : σc t.succ = σc t.castSucc * τ := by
          apply Equiv.ext; intro y
          change σc t.succ y = σc t.castSucc (τ y)
          rw [hτ_e y]
          by_cases hfix : π y = y
          · have hnot : ¬ ∃ o ∈ ord t, y ∈ o.1 := by
              rintro ⟨o, _, hyo⟩; exact horb_nonFix o.1 o.2 y hyo hfix
            rw [if_neg hnot]
            have heq_mm : σmin y = σmax y := by rw [← hπ_apply, hfix]
            rcases htwo_vals (σc t.succ) (hσc_mem t.succ) y with e1 | e1 <;>
              rcases htwo_vals (σc t.castSucc) (hσc_mem t.castSucc) y with e2 | e2 <;>
              simp [e1, e2, heq_mm]
          · have hyO : orb y ∈ Orbs := Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfix⟩, rfl⟩
            let oy : OrbitIdx := ⟨orb y, hyO⟩
            have hy_in : y ∈ oy.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, rfl⟩
            have huniq_o : (∃ o ∈ ord t, y ∈ o.1) ↔ oy ∈ ord t := by
              constructor
              · rintro ⟨o, ho, hyo⟩
                have heq : oy = o := by
                  apply Subtype.ext
                  by_contra hne
                  exact Finset.disjoint_left.mp (horb_disj oy.1 oy.2 o.1 o.2 hne) hy_in hyo
                rwa [heq]
              · intro h; exact ⟨oy, h, hy_in⟩
            by_cases hoy : oy ∈ ord t
            · rw [if_pos (huniq_o.mpr hoy)]
              have hstep := (hchain_step t oy).2.mpr hoy
              rw [← hσc_bits t.castSucc, ← hσc_bits t.succ] at hstep
              simp only [toBits, decide_eq_false_iff_not, decide_eq_true_eq] at hstep
              have h1 : σc t.castSucc y ≠ σmax y := fun h => hstep.1
                ((hσ_const_O _ (hσc_mem t.castSucc) oy.1 oy.2 y hy_in (repO oy) (hrepO_mem oy)).mp h)
              have h1min : σc t.castSucc y = σmin y := (htwo_vals _ (hσc_mem t.castSucc) y).resolve_right h1
              have hπy_in : π y ∈ oy.1 := horb_inv y y hy_in
              have h1π : σc t.castSucc (π y) ≠ σmax (π y) := fun h => hstep.1
                ((hσ_const_O _ (hσc_mem t.castSucc) oy.1 oy.2 (π y) hπy_in (repO oy) (hrepO_mem oy)).mp h)
              have h1πmin : σc t.castSucc (π y) = σmin (π y) :=
                (htwo_vals _ (hσc_mem t.castSucc) (π y)).resolve_right h1π
              have h2 : σc t.succ y = σmax y :=
                (hσ_const_O _ (hσc_mem t.succ) oy.1 oy.2 y hy_in (repO oy) (hrepO_mem oy)).mpr hstep.2
              rw [h2, h1πmin, hπ_apply]
            · rw [if_neg (fun h => hoy (huniq_o.mp h))]
              have hnot_flip := mt (hchain_step t oy).2.mp hoy
              have hle := (hchain_step t oy).1
              have hsame : chain t.castSucc oy = chain t.succ oy := by
                cases h1 : chain t.castSucc oy <;> cases h2 : chain t.succ oy
                · rfl
                · exact (hnot_flip ⟨h1, h2⟩).elim
                · exact absurd (hle h1) (by rw [h2]; decide)
                · rfl
              rw [← hσc_bits t.castSucc, ← hσc_bits t.succ] at hsame
              simp only [toBits, decide_eq_decide] at hsame
              have hiff : σc t.castSucc y = σmax y ↔ σc t.succ y = σmax y :=
                (hσ_const_O _ (hσc_mem t.castSucc) oy.1 oy.2 y hy_in (repO oy) (hrepO_mem oy)).trans
                  (hsame.trans (hσ_const_O _ (hσc_mem t.succ) oy.1 oy.2 y hy_in (repO oy) (hrepO_mem oy)).symm)
              rcases htwo_vals _ (hσc_mem t.castSucc) y with e1 | e1 <;>
                rcases htwo_vals _ (hσc_mem t.succ) y with e2 | e2
              · rw [e1, e2]
              · exfalso
                have := hiff.mpr e2
                exact hfix (σmin.injective (by rw [hπ_apply, ← this, e1]))
              · exfalso
                have := hiff.mp e1
                exact hfix (σmin.injective (by rw [hπ_apply, ← this, e2]))
              · rw [e1, e2]
        rw [hσ_eq, map_mul, hτ_s]

      let oddSteps : Finset (Fin P.card) :=
        Finset.univ.filter (fun t => (∑ o ∈ ord t, (o.1.card - 1)) % 2 = 1)
      have hodd_card : oddSteps.card ≤ 1 := by
        by_contra hgt
        push Not at hgt
        obtain ⟨t1, ht1, t2, ht2, hne⟩ := Finset.one_lt_card.mp hgt
        wlog hlt : t1.1 < t2.1 generalizing t1 t2
        · exact this t2 ht2 t1 ht1 hne.symm (by have := Fin.val_ne_of_ne hne; omega)
        have hflip : ∀ t ∈ oddSteps,
            Equiv.Perm.sign (σc t.succ) = - Equiv.Perm.sign (σc t.castSucc) := by
          intro t ht
          have hodd := (Finset.mem_filter.mp ht).2
          have hpow : (-1 : ℤˣ) ^ (∑ o ∈ ord t, (o.1.card - 1)) = -1 := by
            rw [← Nat.div_add_mod (∑ o ∈ ord t, (o.1.card - 1)) 2, hodd, pow_add, pow_mul]
            simp
          rw [hsign_step t, hpow, mul_neg, mul_one]
        have hf1 := hflip t1 ht1
        have hf2 := hflip t2 ht2
        have hmono_range : ∀ (a b : Fin (P.card + 1)), a.1 ≤ b.1 →
            ((∀ t : Fin P.card, Equiv.Perm.sign (σc t.castSucc) = -1 → Equiv.Perm.sign (σc t.succ) = -1) →
              Equiv.Perm.sign (σc a) = -1 → Equiv.Perm.sign (σc b) = -1) ∧
            ((∀ t : Fin P.card, Equiv.Perm.sign (σc t.succ) = -1 → Equiv.Perm.sign (σc t.castSucc) = -1) →
              Equiv.Perm.sign (σc b) = -1 → Equiv.Perm.sign (σc a) = -1) := by
          intro a b hab
          obtain ⟨d, hd⟩ : ∃ d, a.1 + d = b.1 := ⟨b.1 - a.1, by omega⟩
          induction d generalizing b with
          | zero =>
            have : a = b := by ext; omega
            subst this; exact ⟨fun _ h => h, fun _ h => h⟩
          | succ d ih =>
            let b' : Fin (P.card + 1) := ⟨a.1 + d, by omega⟩
            let tb : Fin P.card := ⟨a.1 + d, by omega⟩
            have hb_eq : b = tb.succ := by ext; simp [tb]; omega
            have hb'_eq : b' = tb.castSucc := by ext; simp [b', tb]
            have hprev := ih b' (by dsimp only [b']; omega) rfl
            rw [hb_eq]
            rw [hb'_eq] at hprev
            exact ⟨fun hm ha => hm tb (hprev.1 hm ha), fun hm hb => hprev.2 hm (hm tb hb)⟩
        rcases hsign_mono with hm | hm
        · rcases Int.units_eq_one_or (Equiv.Perm.sign (σc t1.castSucc)) with h1 | h1
          · rw [h1] at hf1
            have h2 := (hmono_range t1.succ t2.castSucc (by simp; omega)).1 hm (by simpa using hf1)
            have h3 := hm t2 h2
            rw [h2] at hf2
            rw [h3] at hf2
            exact absurd hf2 (by decide)
          · have h2 := hm t1 h1
            rw [h1, h2] at hf1
            exact absurd hf1 (by decide)
        · rcases Int.units_eq_one_or (Equiv.Perm.sign (σc t2.succ)) with h2 | h2
          · rw [h2] at hf2
            have h2' : Equiv.Perm.sign (σc t2.castSucc) = -1 := by
              rcases Int.units_eq_one_or (Equiv.Perm.sign (σc t2.castSucc)) with he | he
              · rw [he] at hf2; exact absurd hf2 (by decide)
              · exact he
            have h1 := (hmono_range t1.succ t2.castSucc (by simp; omega)).2 hm h2'
            have h1' := hm t1 h1
            rw [h1, h1'] at hf1
            exact absurd hf1 (by decide)
          · have h2' := hm t2 h2
            rw [h2, h2'] at hf2
            exact absurd hf2 (by decide)

      let wt (t : Fin P.card) : ℕ := ∑ o ∈ ord t, o.1.card
      have hwt_sum : (∑ t : Fin P.card, wt t) ≤ n := by
        have hdisj_t : ∀ t1 ∈ (Finset.univ : Finset (Fin P.card)),
            ∀ t2 ∈ (Finset.univ : Finset (Fin P.card)), t1 ≠ t2 →
            Disjoint ((ord t1).biUnion Subtype.val) ((ord t2).biUnion Subtype.val) := by
          intro t1 _ t2 _ hne
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          obtain ⟨o1, ho1, hx1⟩ := Finset.mem_biUnion.mp hx1
          obtain ⟨o2, ho2, hx2⟩ := Finset.mem_biUnion.mp hx2
          have hord_disj := hP_disj (ord t1) (hord_mem t1) (ord t2) (hord_mem t2) (fun h => hne (hord_inj h))
          have ho_ne : o1.1 ≠ o2.1 := fun h =>
            Finset.disjoint_left.mp hord_disj ho1 (Subtype.ext h ▸ ho2)
          exact Finset.disjoint_left.mp (horb_disj o1.1 o1.2 o2.1 o2.2 ho_ne) hx1 hx2
        have hwt_eq : ∀ t : Fin P.card, wt t = ((ord t).biUnion Subtype.val).card := by
          intro t
          rw [Finset.card_biUnion]
          intro o1 _ o2 _ hne
          exact horb_disj o1.1 o1.2 o2.1 o2.2 (fun h => hne (Subtype.ext h))
        calc (∑ t : Fin P.card, wt t)
            = ∑ t : Fin P.card, ((ord t).biUnion Subtype.val).card := Finset.sum_congr rfl (fun t _ => hwt_eq t)
          _ = ((Finset.univ : Finset (Fin P.card)).biUnion (fun t => (ord t).biUnion Subtype.val)).card :=
              (Finset.card_biUnion hdisj_t).symm
          _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = n := by simp
      have hwt_ge2 : ∀ t : Fin P.card, 2 ≤ wt t := by
        intro t
        obtain ⟨o0, ho0⟩ := hP_ne (ord t) (hord_mem t)
        have hle := Finset.single_le_sum (f := fun o : OrbitIdx => o.1.card) (fun _ _ => Nat.zero_le _) ho0
        have h2 := horb_card_ge2 o0.1 o0.2
        dsimp only [wt]
        omega
      have hwt_ge3 : ∀ t : Fin P.card, t ∉ oddSteps → 3 ≤ wt t := by
        intro t ht
        have heven : (∑ o ∈ ord t, (o.1.card - 1)) % 2 = 0 := by
          simp only [oddSteps, Finset.mem_filter, Finset.mem_univ, true_and] at ht
          exact (Nat.mod_two_eq_zero_or_one _).resolve_right ht
        by_cases h1 : (ord t).card = 1
        · obtain ⟨o0, ho0⟩ := Finset.card_eq_one.mp h1
          rw [ho0, Finset.sum_singleton] at heven
          have h2 := horb_card_ge2 o0.1 o0.2
          have hwt1 : wt t = o0.1.card := by dsimp only [wt]; rw [ho0, Finset.sum_singleton]
          omega
        · have hge2 : 2 ≤ (ord t).card := by
            have hpos := Finset.card_pos.mpr (hP_ne (ord t) (hord_mem t))
            omega
          have h4 : 2 * (ord t).card ≤ wt t := by
            calc 2 * (ord t).card = ∑ _o ∈ ord t, 2 := by
                  rw [Finset.sum_const, smul_eq_mul, mul_comm]
              _ ≤ ∑ o ∈ ord t, o.1.card := Finset.sum_le_sum (fun o _ => horb_card_ge2 o.1 o.2)
          omega
      have hP_le3 : P.card ≤ (n + 1) / 3 := by
        have hsum3 : 3 * P.card ≤ (∑ t : Fin P.card, wt t) + oddSteps.card := by
          have hsplit : (∑ _t : Fin P.card, 3) ≤
              (∑ t : Fin P.card, (wt t + if t ∈ oddSteps then 1 else 0)) := by
            apply Finset.sum_le_sum
            intro t _
            by_cases ht : t ∈ oddSteps
            · simp only [ht, ↓reduceIte]; have := hwt_ge2 t; omega
            · simp only [ht, ↓reduceIte, add_zero]; exact hwt_ge3 t ht
          have hL : (∑ _t : Fin P.card, 3) = 3 * P.card := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
          have hR : (∑ t : Fin P.card, if t ∈ oddSteps then 1 else 0) = oddSteps.card := by
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
            congr 1; ext t; simp
          rw [hL, Finset.sum_add_distrib, hR] at hsplit
          exact hsplit
        omega

      have horb_even_if_clean : ∀ O ∈ Orbs, Disjoint O R → Disjoint (O.image σmin) Col →
          O.card % 2 = 0 := by
        intro O hO hdisjR hdisjC
        have hsum1 : (∑ i ∈ O, ((if i ∈ U then (1 : ZMod 2) else 0) +
            (if σmin i ∈ T then (1 : ZMod 2) else 0))) = (O.card : ZMod 2) := by
          have hterm : ∀ i ∈ O,
              ((if i ∈ U then (1 : ZMod 2) else 0) + (if σmin i ∈ T then (1 : ZMod 2) else 0)) = 1 := by
            intro i hi
            have hiR : i ∉ R := Finset.disjoint_left.mp hdisjR hi
            have hjC : σmin i ∉ Col :=
              Finset.disjoint_left.mp hdisjC (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
            have hi_nf : π i ≠ i := horb_nonFix O hO i hi
            have hne_mm : σmin i ≠ σmax i := fun h => hi_nf (σmin.injective (by rw [hπ_apply, h]))
            have hminR : p (some (i, σmin i)) ∈ Rshore := (hmin_prop σmax hσmax_mem i hne_mm.symm).1
            have hnotD : p (some (i, σmin i)) ∉ D := (Finset.mem_sdiff.mp hminR).2
            have hnotS : p (some (i, σmin i)) ∉ S := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hminR).1).2
            have hiff := hRC_spec i hiR (σmin i) hjC hnotD
            by_cases hU : i ∈ U <;> by_cases hT : σmin i ∈ T
            · exfalso; exact hnotS (hiff.mpr (by simp [hU, hT]))
            · simp [hU, hT]
            · simp [hU, hT]
            · exfalso; exact hnotS (hiff.mpr (by simp [hU, hT]))
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hsum2 : (∑ i ∈ O, ((if i ∈ U then (1 : ZMod 2) else 0) +
            (if σmax i ∈ T then (1 : ZMod 2) else 0))) = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          have hiR : i ∉ R := Finset.disjoint_left.mp hdisjR hi
          have hπi : π i ∈ O := by
            obtain ⟨x0, _, rfl⟩ := Finset.mem_image.mp hO
            exact horb_inv x0 i hi
          have hjC : σmax i ∉ Col := by
            rw [← hπ_apply]
            exact Finset.disjoint_left.mp hdisjC (Finset.mem_image.mpr ⟨π i, hπi, rfl⟩)
          have hi_nf : π i ≠ i := horb_nonFix O hO i hi
          have hne_mm : σmin i ≠ σmax i := fun h => hi_nf (σmin.injective (by rw [hπ_apply, h]))
          have hmaxL : p (some (i, σmax i)) ∈ Lshore := (hmin_prop σmax hσmax_mem i hne_mm.symm).2
          have hnotD : p (some (i, σmax i)) ∉ D := (Finset.mem_sdiff.mp hmaxL).2
          have hinS : p (some (i, σmax i)) ∈ S := (Finset.mem_sdiff.mp hmaxL).1
          have hiff := (hRC_spec i hiR (σmax i) hjC hnotD).mp hinS
          by_cases hU : i ∈ U <;> by_cases hT : σmax i ∈ T
          · simp [hU, hT]; decide
          · exfalso; exact hT (hiff.mp hU)
          · exfalso; exact hU (hiff.mpr hT)
          · simp [hU, hT]
        have hsameT : (∑ i ∈ O, if σmax i ∈ T then (1 : ZMod 2) else 0) =
            ∑ i ∈ O, if σmin i ∈ T then (1 : ZMod 2) else 0 := by
          refine Finset.sum_bij (fun i _ => π i) ?_ ?_ ?_ ?_
          · intro i hi
            obtain ⟨x0, _, rfl⟩ := Finset.mem_image.mp hO
            exact horb_inv x0 i hi
          · intro i1 _ i2 _ hEq; exact π.injective hEq
          · intro y hy
            obtain ⟨x0, _, rfl⟩ := Finset.mem_image.mp hO
            have hy' : π.symm y ∈ orb x0 := by

              have hcard_img : ((orb x0).image π).card = (orb x0).card :=
                Finset.card_image_of_injective _ π.injective
              have hsub : (orb x0).image π ⊆ orb x0 := by
                intro z hz; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz; exact horb_inv x0 a ha
              have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_img.symm)
              rw [← heq] at hy
              obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
              simpa using ha
            exact ⟨π.symm y, hy', π.apply_symm_apply y⟩
          · intro i _; rw [hπ_apply]
        rw [Finset.sum_add_distrib] at hsum1 hsum2
        rw [hsameT] at hsum2
        have hz : (O.card : ZMod 2) = 0 := hsum1.symm.trans hsum2
        exact (ZMod.natCast_eq_zero_iff_even.mp hz).two_dvd |> Nat.mod_eq_zero_of_dvd

      let hit (t : Fin P.card) : ℕ :=
        (((ord t).biUnion Subtype.val) ∩ R).card +
        ((((ord t).biUnion Subtype.val).image σmin) ∩ Col).card
      have hhit_sum : (∑ t : Fin P.card, hit t) ≤ s := by
        have hdisj_row : ∀ t1 ∈ (Finset.univ : Finset (Fin P.card)),
            ∀ t2 ∈ (Finset.univ : Finset (Fin P.card)), t1 ≠ t2 →
            Disjoint (((ord t1).biUnion Subtype.val) ∩ R) (((ord t2).biUnion Subtype.val) ∩ R) := by
          intro t1 _ t2 _ hne
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          obtain ⟨o1, ho1, hx1⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp hx1).1
          obtain ⟨o2, ho2, hx2⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp hx2).1
          have hord_disj := hP_disj (ord t1) (hord_mem t1) (ord t2) (hord_mem t2) (fun h => hne (hord_inj h))
          have ho_ne : o1.1 ≠ o2.1 := fun h =>
            Finset.disjoint_left.mp hord_disj ho1 (Subtype.ext h ▸ ho2)
          exact Finset.disjoint_left.mp (horb_disj o1.1 o1.2 o2.1 o2.2 ho_ne) hx1 hx2
        have hdisj_col : ∀ t1 ∈ (Finset.univ : Finset (Fin P.card)),
            ∀ t2 ∈ (Finset.univ : Finset (Fin P.card)), t1 ≠ t2 →
            Disjoint ((((ord t1).biUnion Subtype.val).image σmin) ∩ Col)
              ((((ord t2).biUnion Subtype.val).image σmin) ∩ Col) := by
          intro t1 _ t2 _ hne
          rw [Finset.disjoint_left]
          intro j hj1 hj2
          obtain ⟨x1, hx1, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hj1).1
          obtain ⟨x2, hx2, hx2eq⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hj2).1
          have hx12 : x1 = x2 := σmin.injective hx2eq.symm
          subst hx12
          obtain ⟨o1, ho1, hx1⟩ := Finset.mem_biUnion.mp hx1
          obtain ⟨o2, ho2, hx2⟩ := Finset.mem_biUnion.mp hx2
          have hord_disj := hP_disj (ord t1) (hord_mem t1) (ord t2) (hord_mem t2) (fun h => hne (hord_inj h))
          have ho_ne : o1.1 ≠ o2.1 := fun h =>
            Finset.disjoint_left.mp hord_disj ho1 (Subtype.ext h ▸ ho2)
          exact Finset.disjoint_left.mp (horb_disj o1.1 o1.2 o2.1 o2.2 ho_ne) hx1 hx2
        rw [Finset.sum_add_distrib, ← Finset.card_biUnion hdisj_row, ← Finset.card_biUnion hdisj_col]
        have hsubR : (Finset.univ.biUnion fun t : Fin P.card => ((ord t).biUnion Subtype.val) ∩ R) ⊆ R := by
          intro x hx; obtain ⟨_, _, h⟩ := Finset.mem_biUnion.mp hx; exact (Finset.mem_inter.mp h).2
        have hsubC : (Finset.univ.biUnion fun t : Fin P.card => (((ord t).biUnion Subtype.val).image σmin) ∩ Col) ⊆ Col := by
          intro x hx; obtain ⟨_, _, h⟩ := Finset.mem_biUnion.mp hx; exact (Finset.mem_inter.mp h).2
        have h1 := Finset.card_le_card hsubR
        have h2 := Finset.card_le_card hsubC
        omega
      have hwt_hit_ge4 : ∀ t : Fin P.card, t ∉ oddSteps → 4 ≤ wt t + hit t := by
        intro t ht
        have h3 := hwt_ge3 t ht
        by_cases h4 : 4 ≤ wt t
        · omega
        · have hw3 : wt t = 3 := by omega
          have h1 : (ord t).card = 1 := by
            by_contra hne1
            have hge2 : 2 ≤ (ord t).card := by
              have hpos := Finset.card_pos.mpr (hP_ne (ord t) (hord_mem t))
              omega
            have hge4 : 2 * (ord t).card ≤ wt t := by
              calc 2 * (ord t).card = ∑ _o ∈ ord t, 2 := by simp [mul_comm]
                _ ≤ ∑ o ∈ ord t, o.1.card := Finset.sum_le_sum (fun o _ => horb_card_ge2 o.1 o.2)
            omega
          obtain ⟨o0, ho0⟩ := Finset.card_eq_one.mp h1
          have ho0_card : o0.1.card = 3 := by
            have hwt1 : wt t = o0.1.card := by dsimp only [wt]; rw [ho0, Finset.sum_singleton]
            omega
          have hhit_pos : 1 ≤ hit t := by
            by_contra h0
            have hhit0 : hit t = 0 := by omega
            have hbi : (ord t).biUnion Subtype.val = o0.1 := by rw [ho0, Finset.singleton_biUnion]
            simp only [hit, hbi, Nat.add_eq_zero_iff, Finset.card_eq_zero,
              ← Finset.disjoint_iff_inter_eq_empty] at hhit0
            have heven := horb_even_if_clean o0.1 o0.2 hhit0.1 hhit0.2
            omega
          omega
      have hP_le4 : P.card ≤ (n + s + 2) / 4 := by
        have hsum4 : 4 * P.card ≤ (∑ t : Fin P.card, wt t) + (∑ t : Fin P.card, hit t) + 2 * oddSteps.card := by
          have hsplit : (∑ _t : Fin P.card, 4) ≤
              (∑ t : Fin P.card, (wt t + hit t + if t ∈ oddSteps then 2 else 0)) := by
            apply Finset.sum_le_sum
            intro t _
            by_cases ht : t ∈ oddSteps
            · simp only [ht, ↓reduceIte]; have := hwt_ge2 t; omega
            · simp only [ht, ↓reduceIte, add_zero]; exact hwt_hit_ge4 t ht
          have hL4 : (∑ _t : Fin P.card, 4) = 4 * P.card := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
          have hsum2 : (∑ t : Fin P.card, if t ∈ oddSteps then 2 else 0) = 2 * oddSteps.card := by
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
            congr 2; ext t; simp
          rw [hL4, Finset.sum_add_distrib, Finset.sum_add_distrib, hsum2] at hsplit
          exact hsplit
        omega
      have hP_le : P.card ≤ Bexp := le_min hP_le3 hP_le4
      calc (fiber Δ).card ≤ Ffull.card := Finset.card_le_card hF_sub
        _ = L.card := hL_card_eq
        _ ≤ 2 ^ P.card := hL_le_pow
        _ ≤ 2 ^ Bexp := Nat.pow_le_pow_right (by omega) hP_le

  calc n.factorial = Fintype.card (Equiv.Perm (Fin n)) := by rw [Fintype.card_perm, Fintype.card_fin]
    _ = ∑ Δ ∈ D.powerset, (fiber Δ).card := hpart
    _ ≤ ∑ _Δ ∈ D.powerset, 2 ^ Bexp := Finset.sum_le_sum hfiber_le
    _ = D.powerset.card * 2 ^ Bexp := by rw [Finset.sum_const, smul_eq_mul]
    _ = 2 ^ D.card * 2 ^ Bexp := by rw [Finset.card_powerset]
    _ ≤ 2 ^ d * 2 ^ Bexp := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hD)
    _ = 2 ^ (d + Bexp) := by rw [← pow_add]

private def shoreU (n : ℕ) : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.1 < n / 2)

private def isPortS (n : ℕ) (z : Port n) : Bool :=
  match z with
  | none => true
  | some (i, j) => decide ((i ∈ shoreU n) ↔ (j ∈ shoreU n))

private structure Piece (n q : ℕ) where
  fix1 : Finset (Port n)
  fix0 : Finset (Port n)
  sw0 : Fin q → Finset (Port n)
  sw1 : Fin q → Finset (Port n)
  sw0_shore : ∀ t z, z ∈ sw0 t → isPortS n z = true
  sw1_shore : ∀ t z, z ∈ sw1 t → isPortS n z = false
  eval : (Fin q → Bool) → Equiv.Perm (Fin n)
  eval_spec : ∀ (y : Fin q → Bool) (z : Port n),
    (z ∈ permPortSet (eval y) ↔
      z ∈ fix1 ∨ ∃ t : Fin q, (y t = false ∧ z ∈ sw0 t) ∨ (y t = true ∧ z ∈ sw1 t)) ∧
    (z ∉ permPortSet (eval y) ↔
      z ∈ fix0 ∨ ∃ t : Fin q, (y t = true ∧ z ∈ sw0 t) ∨ (y t = false ∧ z ∈ sw1 t))

private def piecePerms {n q : ℕ} (P : Piece n q) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.image P.eval

private lemma piecePerms_card_le {n q : ℕ} (P : Piece n q) :
    (piecePerms P).card ≤ 2 ^ q := by
  calc (piecePerms P).card ≤ (Finset.univ : Finset (Fin q → Bool)).card := Finset.card_image_le
    _ = 2 ^ q := by simp

private lemma card_filter_add_not {α : Type*} [DecidableEq α] (s : Finset α) (p : α → Prop)
    [DecidablePred p] : (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))]
  congr 1; ext x; simp; tauto

private lemma card_perm_with_even_pairs (m a : ℕ) (v : Fin (2 * m) → Bool)
    (hv : (Finset.univ.filter (fun i => v i = true)).card = 2 * a) :
    (Finset.univ.filter (fun τ : Equiv.Perm (Fin (2 * m)) =>
      ∀ r : Fin m, v (τ ⟨2 * r.1, by omega⟩) = v (τ ⟨2 * r.1 + 1, by omega⟩))).card =
      m.choose a * (2 * a).factorial * (2 * (m - a)).factorial := by
  classical
  have ha_le : a ≤ m := by
    have hle := Finset.card_le_univ (Finset.univ.filter (fun i : Fin (2 * m) => v i = true))
    rw [hv, Fintype.card_fin] at hle; omega
  let Tset : Finset (Fin (2 * m)) := Finset.univ.filter (fun i => v i = true)
  let Fset : Finset (Fin (2 * m)) := Finset.univ.filter (fun i => v i = false)
  have hTcard : Tset.card = 2 * a := hv
  have hFcard : Fset.card = 2 * (m - a) := by
    have htot := card_filter_add_not (Finset.univ : Finset (Fin (2 * m))) (fun i => v i = true)
    have hFeq : Fset = Finset.univ.filter (fun i : Fin (2 * m) => ¬ v i = true) := by
      ext i; simp [Fset]
    rw [hFeq, Finset.card_univ, Fintype.card_fin] at *
    omega
  let goodPerms : Finset (Equiv.Perm (Fin (2 * m))) :=
    Finset.univ.filter (fun τ =>
      ∀ r : Fin m, v (τ ⟨2 * r.1, by omega⟩) = v (τ ⟨2 * r.1 + 1, by omega⟩))

  let pairA (τ : Equiv.Perm (Fin (2 * m))) : Finset (Fin m) :=
    Finset.univ.filter (fun r : Fin m => v (τ ⟨2 * r.1, by omega⟩) = true)
  have hA_card : ∀ τ ∈ goodPerms, (pairA τ).card = a := by
    intro τ hτ
    have hgood := (Finset.mem_filter.mp hτ).2
    have h2 : 2 * (pairA τ).card = Tset.card := by
      let ev (r : Fin m) : Fin (2 * m) := ⟨2 * r.1, by omega⟩
      let od (r : Fin m) : Fin (2 * m) := ⟨2 * r.1 + 1, by omega⟩
      let S1 := (pairA τ).image (fun r => τ (ev r))
      let S2 := (pairA τ).image (fun r => τ (od r))
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        obtain ⟨r1, _, rfl⟩ := Finset.mem_image.mp hx1
        obtain ⟨r2, _, hEq⟩ := Finset.mem_image.mp hx2
        have := congrArg Fin.val (τ.injective hEq)
        dsimp only [ev, od] at this
        omega
      have hunion : S1 ∪ S2 = Tset := by
        ext x
        simp only [S1, S2, Tset, pairA, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
          · exact hr
          · rw [← hgood r]; exact hr
        · intro hx
          let j := τ.symm x
          have hj : τ j = x := τ.apply_symm_apply x
          let r : Fin m := ⟨j.1 / 2, by omega⟩
          by_cases hev : j.1 % 2 = 0
          · left
            have hje : j = ev r := by ext; simp [ev, r]; omega
            refine ⟨r, ?_, by rw [← hje, hj]⟩
            change v (τ (ev r)) = true
            rw [← hje, hj]; exact hx
          · right
            have hjo : j = od r := by ext; simp [od, r]; omega
            refine ⟨r, ?_, by rw [← hjo, hj]⟩
            change v (τ (ev r)) = true
            rw [hgood r]
            change v (τ (od r)) = true
            rw [← hjo, hj]; exact hx
      have hc1 : S1.card = (pairA τ).card := Finset.card_image_of_injective _ (fun r1 r2 h => by
        have := congrArg Fin.val (τ.injective h); ext; dsimp only [ev] at this; omega)
      have hc2 : S2.card = (pairA τ).card := Finset.card_image_of_injective _ (fun r1 r2 h => by
        have := congrArg Fin.val (τ.injective h); ext; dsimp only [od] at this; omega)
      rw [← hunion, Finset.card_union_of_disjoint hdisj, hc1, hc2]; omega
    omega

  have hpart : goodPerms.card = ∑ A ∈ (Finset.univ : Finset (Fin m)).powersetCard a,
      (goodPerms.filter (fun τ => pairA τ = A)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext τ
      simp only [Finset.mem_biUnion, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_filter]
      exact ⟨fun h => ⟨pairA τ, hA_card τ h, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
    · intro A1 _ A2 _ hne
      change Disjoint (goodPerms.filter (fun τ => pairA τ = A1)) (goodPerms.filter (fun τ => pairA τ = A2))
      rw [Finset.disjoint_left]
      intro τ h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hpart]

  have hfiber : ∀ A ∈ (Finset.univ : Finset (Fin m)).powersetCard a,
      (goodPerms.filter (fun τ => pairA τ = A)).card = (2 * a).factorial * (2 * (m - a)).factorial := by
    intro A hA
    have hAcard : A.card = a := (Finset.mem_powersetCard.mp hA).2
    let domT : Finset (Fin (2 * m)) := Finset.univ.filter (fun j => ⟨j.1 / 2, by omega⟩ ∈ A)
    let domF : Finset (Fin (2 * m)) := Finset.univ.filter (fun j => ⟨j.1 / 2, by omega⟩ ∉ A)
    have hdomT_card : domT.card = 2 * a := by
      have h1 : domT = A.image (fun r : Fin m => (⟨2 * r.1, by omega⟩ : Fin (2 * m))) ∪
          A.image (fun r : Fin m => (⟨2 * r.1 + 1, by omega⟩ : Fin (2 * m))) := by
        ext j
        simp only [domT, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image]
        constructor
        · intro hj
          by_cases hev : j.1 % 2 = 0
          · left; exact ⟨⟨j.1 / 2, by omega⟩, hj, by ext; dsimp only; omega⟩
          · right; exact ⟨⟨j.1 / 2, by omega⟩, hj, by ext; dsimp only; omega⟩
        · rintro (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
          · have : (⟨2 * r.1 / 2, by omega⟩ : Fin m) = r := by ext; simp
            rwa [this]
          · have : (⟨(2 * r.1 + 1) / 2, by omega⟩ : Fin m) = r := by ext; dsimp only; omega
            rwa [this]
      have hdisj : Disjoint (A.image (fun r : Fin m => (⟨2 * r.1, by omega⟩ : Fin (2 * m))))
          (A.image (fun r : Fin m => (⟨2 * r.1 + 1, by omega⟩ : Fin (2 * m)))) := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        obtain ⟨r1, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨r2, _, hEq⟩ := Finset.mem_image.mp h2
        have := congrArg Fin.val hEq; dsimp only at this; omega
      rw [h1, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ (fun r1 r2 h => by have := congrArg Fin.val h; ext; dsimp only at this; omega),
          Finset.card_image_of_injective _ (fun r1 r2 h => by have := congrArg Fin.val h; ext; dsimp only at this; omega),
          hAcard]
      omega
    have hdomF_card : domF.card = 2 * (m - a) := by
      have htot := card_filter_add_not
        (Finset.univ : Finset (Fin (2 * m))) (fun j => (⟨j.1 / 2, by omega⟩ : Fin m) ∈ A)
      rw [Finset.card_univ, Fintype.card_fin] at htot
      change domT.card + domF.card = 2 * m at htot
      omega
    have hmem_fiber : ∀ τ : Equiv.Perm (Fin (2 * m)),
        (τ ∈ goodPerms.filter (fun τ => pairA τ = A)) ↔ (∀ j : Fin (2 * m), j ∈ domT ↔ τ j ∈ Tset) := by
      intro τ
      simp only [Finset.mem_filter, goodPerms, pairA, domT, Tset, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hgood, hAeq⟩ j
        let r : Fin m := ⟨j.1 / 2, by omega⟩
        have hr_iff : r ∈ A ↔ v (τ ⟨2 * r.1, by omega⟩) = true := by
          rw [← hAeq]; simp [r]
        change r ∈ A ↔ v (τ j) = true
        rw [hr_iff]
        by_cases hev : j.1 % 2 = 0
        · have hj : τ j = τ ⟨2 * r.1, by omega⟩ := congrArg τ (by ext; dsimp only [r]; omega)
          rw [hj]
        · have hj : τ j = τ ⟨2 * r.1 + 1, by omega⟩ := congrArg τ (by ext; dsimp only [r]; omega)
          rw [hj, hgood r]
      · intro hiff
        refine ⟨fun r => ?_, ?_⟩
        · have h1 := hiff ⟨2 * r.1, by omega⟩
          have h2 := hiff ⟨2 * r.1 + 1, by omega⟩
          have hd1 : (⟨2 * r.1 / 2, by omega⟩ : Fin m) = r := by ext; simp
          have hd2 : (⟨(2 * r.1 + 1) / 2, by omega⟩ : Fin m) = r := by ext; dsimp only; omega
          rw [hd1] at h1; rw [hd2] at h2
          exact Bool.eq_iff_iff.mpr (h1.symm.trans h2)
        · ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have h1 := hiff ⟨2 * r.1, by omega⟩
          have hd1 : (⟨2 * r.1 / 2, by omega⟩ : Fin m) = r := by ext; simp
          rw [hd1] at h1
          exact h1.symm

    let Fib := goodPerms.filter (fun τ => pairA τ = A)
    have hbij : Nonempty ({ τ : Equiv.Perm (Fin (2 * m)) // τ ∈ Fib } ≃
        (({ j // j ∈ domT } ≃ { x // x ∈ Tset }) × ({ j // j ∈ domF } ≃ { x // x ∈ Fset }))) := by
      let toP : { τ : Equiv.Perm (Fin (2 * m)) // τ ∈ Fib } →
          ({ j // j ∈ domT } ≃ { x // x ∈ Tset }) × ({ j // j ∈ domF } ≃ { x // x ∈ Fset }) :=
        fun ⟨τ, hτ⟩ =>
          have hiff := (hmem_fiber τ).mp hτ
          (⟨fun j => ⟨τ j.1, (hiff j.1).mp j.2⟩,
            fun x => ⟨τ.symm x.1, (hiff (τ.symm x.1)).mpr (by rw [τ.apply_symm_apply]; exact x.2)⟩,
            fun j => Subtype.ext (τ.symm_apply_apply j.1),
            fun x => Subtype.ext (τ.apply_symm_apply x.1)⟩,
           ⟨fun j => ⟨τ j.1, by
              have hnotT : τ j.1 ∉ Tset := fun ht => (Finset.mem_filter.mp j.2).2
                ((Finset.mem_filter.mp ((hiff j.1).mpr ht)).2)
              simp only [Tset, Fset, Finset.mem_filter, Finset.mem_univ, true_and] at hnotT ⊢
              exact Bool.eq_false_iff.mpr hnotT⟩,
            fun x => ⟨τ.symm x.1, by
              have hnotT : x.1 ∉ Tset := by
                have hx := (Finset.mem_filter.mp x.2).2
                simp [Tset, hx]
              have hnotD : τ.symm x.1 ∉ domT := fun hd => hnotT (by simpa using (hiff (τ.symm x.1)).mp hd)
              simp only [domT, domF, Finset.mem_filter, Finset.mem_univ, true_and] at hnotD ⊢
              exact hnotD⟩,
            fun j => Subtype.ext (τ.symm_apply_apply j.1),
            fun x => Subtype.ext (τ.apply_symm_apply x.1)⟩)
      let ofP : ({ j // j ∈ domT } ≃ { x // x ∈ Tset }) × ({ j // j ∈ domF } ≃ { x // x ∈ Fset }) →
          { τ : Equiv.Perm (Fin (2 * m)) // τ ∈ Fib } :=
        fun ⟨e1, e2⟩ =>
          let fwd : Fin (2 * m) → Fin (2 * m) := fun j =>
            if h : j ∈ domT then (e1 ⟨j, h⟩).1 else (e2 ⟨j, by
              simp only [domT, domF, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢; exact h⟩).1
          let bwd : Fin (2 * m) → Fin (2 * m) := fun x =>
            if h : x ∈ Tset then (e1.symm ⟨x, h⟩).1 else (e2.symm ⟨x, by
              simp only [Tset, Fset, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
              exact Bool.eq_false_iff.mpr h⟩).1
          let τ : Equiv.Perm (Fin (2 * m)) :=
            ⟨fwd, bwd,
             fun j => by
               dsimp only [fwd, bwd]
               split_ifs with h1 h2 h3
               · exact congrArg Subtype.val (e1.symm_apply_apply ⟨j, h1⟩)
               · exact (h2 (e1 ⟨j, h1⟩).2).elim
               · exfalso
                 have hjF : j ∈ domF := by
                   simp only [domT, domF, Finset.mem_filter, Finset.mem_univ, true_and] at h1 ⊢; exact h1
                 have hf := (Finset.mem_filter.mp (e2 ⟨j, hjF⟩).2).2
                 have ht := (Finset.mem_filter.mp h3).2
                 rw [hf] at ht; cases ht
               · exact congrArg Subtype.val (e2.symm_apply_apply _),
             fun x => by
               dsimp only [fwd, bwd]
               split_ifs with h1 h2 h3
               · exact congrArg Subtype.val (e1.apply_symm_apply ⟨x, h1⟩)
               · exact (h2 (e1.symm ⟨x, h1⟩).2).elim
               · exfalso
                 have hxF : x ∈ Fset := by
                   simp only [Tset, Fset, Finset.mem_filter, Finset.mem_univ, true_and] at h1 ⊢
                   exact Bool.eq_false_iff.mpr h1
                 have hf := (Finset.mem_filter.mp (e2.symm ⟨x, hxF⟩).2).2
                 have ht := (Finset.mem_filter.mp h3).2
                 exact hf ht
               · exact congrArg Subtype.val (e2.apply_symm_apply _)⟩
          ⟨τ, (hmem_fiber τ).mpr (fun j => by
            change j ∈ domT ↔ fwd j ∈ Tset
            dsimp only [fwd]
            split_ifs with h
            · simp [h, (e1 ⟨j, h⟩).2]
            · simp only [h, false_iff]
              intro hT
              have hjF : j ∈ domF := by
                simp only [domT, domF, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢; exact h
              have hf := (Finset.mem_filter.mp (e2 ⟨j, hjF⟩).2).2
              have ht := (Finset.mem_filter.mp hT).2
              rw [hf] at ht; cases ht)⟩
      refine ⟨⟨toP, ofP, ?_, ?_⟩⟩
      · rintro ⟨τ, hτ⟩
        apply Subtype.ext; apply Equiv.ext; intro j
        change (if h : j ∈ domT then τ j else τ j) = τ j
        split_ifs <;> rfl
      · rintro ⟨e1, e2⟩
        apply Prod.ext
        · ext ⟨j, hj⟩; simp [toP, ofP, hj]
        · ext ⟨j, hj⟩
          have hnot : j ∉ domT := by
            simp only [domT, domF, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
          simp [toP, ofP, hnot]
    have hcard_eq : Fib.card = Fintype.card
        (({ j // j ∈ domT } ≃ { x // x ∈ Tset }) × ({ j // j ∈ domF } ≃ { x // x ∈ Fset })) := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr hbij.some
    rw [hcard_eq, Fintype.card_prod]
    have hc1 : Fintype.card ({ j // j ∈ domT } ≃ { x // x ∈ Tset }) = (2 * a).factorial := by
      have e := Fintype.equivOfCardEq (by simp [hdomT_card, hTcard] : Fintype.card { j // j ∈ domT } = Fintype.card { x // x ∈ Tset })
      rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) e.symm), Fintype.card_perm,
          Fintype.card_coe, hdomT_card]
    have hc2 : Fintype.card ({ j // j ∈ domF } ≃ { x // x ∈ Fset }) = (2 * (m - a)).factorial := by
      have e := Fintype.equivOfCardEq (by simp [hdomF_card, hFcard] : Fintype.card { j // j ∈ domF } = Fintype.card { x // x ∈ Fset })
      rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) e.symm), Fintype.card_perm,
          Fintype.card_coe, hdomF_card]
    rw [hc1, hc2]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]

private def cubeBaseAt (n : ℕ) (γ : Equiv.Perm (Fin (n - n / 2))) (π : Equiv.Perm (Fin (n / 2)))
    (u : Fin (n - n / 2)) : Fin n :=
  if hu : u.1 < n / 2 then
    ⟨n / 2 + (γ ⟨(π ⟨u.1, hu⟩).1, by have := (π ⟨u.1, hu⟩).2; omega⟩).1, by
      have := (γ ⟨(π ⟨u.1, hu⟩).1, by have := (π ⟨u.1, hu⟩).2; omega⟩).2; omega⟩
  else
    ⟨n / 2 + (γ u).1, by have := (γ u).2; omega⟩

private def cubeBaseFwd (n : ℕ) (ρ γ : Equiv.Perm (Fin (n - n / 2))) (π : Equiv.Perm (Fin (n / 2)))
    (i : Fin n) : Fin n :=
  if hi : i.1 < n / 2 then
    ⟨(π ⟨i.1, hi⟩).1, by have := (π ⟨i.1, hi⟩).2; omega⟩
  else
    cubeBaseAt n γ π (ρ.symm ⟨i.1 - n / 2, by omega⟩)

private lemma cubeBaseFwd_inj (n : ℕ) (ρ γ : Equiv.Perm (Fin (n - n / 2)))
    (π : Equiv.Perm (Fin (n / 2))) : Function.Injective (cubeBaseFwd n ρ γ π) := by
  intro i1 i2 hEq
  dsimp only [cubeBaseFwd, cubeBaseAt] at hEq
  by_cases h1 : i1.1 < n / 2 <;> by_cases h2 : i2.1 < n / 2
  · simp only [h1, h2, ↓reduceDIte] at hEq
    have hv : (π ⟨i1.1, h1⟩).1 = (π ⟨i2.1, h2⟩).1 := by simpa using congrArg Fin.val hEq
    have := congrArg Fin.val (π.injective (Fin.ext hv))
    exact Fin.ext (by simpa using this)
  · simp only [h1, h2, ↓reduceDIte] at hEq
    split_ifs at hEq with hu2
    · have hv := congrArg Fin.val hEq; dsimp only at hv; have := (π ⟨i1.1, h1⟩).2; omega
    · have hv := congrArg Fin.val hEq; dsimp only at hv; have := (π ⟨i1.1, h1⟩).2; omega
  · simp only [h1, h2, ↓reduceDIte] at hEq
    split_ifs at hEq with hu1
    · have hv := congrArg Fin.val hEq; dsimp only at hv; have := (π ⟨i2.1, h2⟩).2; omega
    · have hv := congrArg Fin.val hEq; dsimp only at hv; have := (π ⟨i2.1, h2⟩).2; omega
  · simp only [h1, h2, ↓reduceDIte] at hEq
    have hu_eq : ρ.symm ⟨i1.1 - n / 2, by omega⟩ = ρ.symm ⟨i2.1 - n / 2, by omega⟩ := by
      by_cases hu1 : (ρ.symm ⟨i1.1 - n / 2, by omega⟩).1 < n / 2 <;>
        by_cases hu2 : (ρ.symm ⟨i2.1 - n / 2, by omega⟩).1 < n / 2 <;>
        simp only [hu1, hu2, ↓reduceDIte] at hEq
      · have hv : (γ ⟨(π ⟨(ρ.symm ⟨i1.1 - n / 2, by omega⟩).1, hu1⟩).1,
            by have := (π ⟨(ρ.symm ⟨i1.1 - n / 2, by omega⟩).1, hu1⟩).2; omega⟩).1 =
            (γ ⟨(π ⟨(ρ.symm ⟨i2.1 - n / 2, by omega⟩).1, hu2⟩).1,
            by have := (π ⟨(ρ.symm ⟨i2.1 - n / 2, by omega⟩).1, hu2⟩).2; omega⟩).1 := by
          have := congrArg Fin.val hEq; dsimp only at this; omega
        have h1' := congrArg Fin.val (γ.injective (Fin.ext hv))
        dsimp only at h1'
        have h2' := congrArg Fin.val (π.injective (Fin.ext h1'))
        exact Fin.ext (by simpa using h2')
      · have hv : (γ ⟨(π ⟨(ρ.symm ⟨i1.1 - n / 2, by omega⟩).1, hu1⟩).1,
            by have := (π ⟨(ρ.symm ⟨i1.1 - n / 2, by omega⟩).1, hu1⟩).2; omega⟩).1 =
            (γ (ρ.symm ⟨i2.1 - n / 2, by omega⟩)).1 := by
          have := congrArg Fin.val hEq; dsimp only at this; omega
        have h1' := congrArg Fin.val (γ.injective (Fin.ext hv))
        dsimp only at h1'
        have := (π ⟨(ρ.symm ⟨i1.1 - n / 2, by omega⟩).1, hu1⟩).2; omega
      · have hv : (γ (ρ.symm ⟨i1.1 - n / 2, by omega⟩)).1 =
            (γ ⟨(π ⟨(ρ.symm ⟨i2.1 - n / 2, by omega⟩).1, hu2⟩).1,
            by have := (π ⟨(ρ.symm ⟨i2.1 - n / 2, by omega⟩).1, hu2⟩).2; omega⟩).1 := by
          have := congrArg Fin.val hEq; dsimp only at this; omega
        have h1' := congrArg Fin.val (γ.injective (Fin.ext hv))
        dsimp only at h1'
        have := (π ⟨(ρ.symm ⟨i2.1 - n / 2, by omega⟩).1, hu2⟩).2; omega
      · have hv : (γ (ρ.symm ⟨i1.1 - n / 2, by omega⟩)).1 = (γ (ρ.symm ⟨i2.1 - n / 2, by omega⟩)).1 := by
          have := congrArg Fin.val hEq; dsimp only at this; omega
        exact γ.injective (Fin.ext hv)
    have hρ := congrArg Fin.val (ρ.symm.injective hu_eq)
    dsimp only at hρ
    exact Fin.ext (by omega)

private noncomputable def cubeBase (n : ℕ) (ρ γ : Equiv.Perm (Fin (n - n / 2)))
    (π : Equiv.Perm (Fin (n / 2))) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (cubeBaseFwd n ρ γ π)
    (Finite.injective_iff_bijective.mp (cubeBaseFwd_inj n ρ γ π))

private noncomputable def cubeEval (n : ℕ) (ρ γ : Equiv.Perm (Fin (n - n / 2)))
    (π : Equiv.Perm (Fin (n / 2))) (x : Fin (n / 2) → Bool) : Equiv.Perm (Fin n) :=
  let k := n / 2
  let sw : Equiv.Perm (Fin n) :=
    (List.finRange k).foldl (fun acc t =>
      if x t then acc * Equiv.swap ⟨t.1, by omega⟩ ⟨k + (ρ ⟨t.1, by omega⟩).1, by have := (ρ ⟨t.1, by omega⟩).2; omega⟩
      else acc) 1
  cubeBase n ρ γ π * sw

private lemma cubeEval_apply_and_sign (n : ℕ) (ρ γ : Equiv.Perm (Fin (n - n / 2)))
    (π : Equiv.Perm (Fin (n / 2))) (x : Fin (n / 2) → Bool) :
    let k := n / 2
    let a (t : Fin k) : Fin n := ⟨t.1, by omega⟩
    let b (t : Fin k) : Fin n := ⟨k + (ρ ⟨t.1, by omega⟩).1, by have := (ρ ⟨t.1, by omega⟩).2; omega⟩
    let c (t : Fin k) : Fin n := ⟨(π t).1, by have := (π t).2; omega⟩
    let d (t : Fin k) : Fin n := ⟨k + (γ ⟨(π t).1, by have := (π t).2; omega⟩).1, by
      have := (γ ⟨(π t).1, by have := (π t).2; omega⟩).2; omega⟩
    (∀ t : Fin k,
      cubeEval n ρ γ π x (a t) = (if x t then d t else c t) ∧
      cubeEval n ρ γ π x (b t) = (if x t then c t else d t)) ∧
    (∀ u : Fin (n - k), k ≤ u.1 →
      cubeEval n ρ γ π x ⟨k + (ρ u).1, by have := (ρ u).2; omega⟩ =
        ⟨k + (γ u).1, by have := (γ u).2; omega⟩) ∧
    Equiv.Perm.sign (cubeEval n ρ γ π x) =
      Equiv.Perm.sign (cubeBase n ρ γ π) * (-1 : ℤˣ) ^ (Finset.univ.filter (fun t : Fin k => x t = true)).card := by
  classical
  intro k a b c d

  let sgnOf (L : List (Fin k)) : Equiv.Perm (Fin n) :=
    L.foldl (fun acc t => if x t then acc * Equiv.swap (a t) (b t) else acc) 1
  have hfold_append : ∀ (L : List (Fin k)) (t : Fin k),
      sgnOf (L ++ [t]) = sgnOf L * (if x t then Equiv.swap (a t) (b t) else 1) := by
    intro L t
    simp only [sgnOf, List.foldl_append, List.foldl_cons, List.foldl_nil]
    split_ifs <;> simp
  have hab_ne : ∀ t : Fin k, a t ≠ b t := fun t h => by
    have := congrArg Fin.val h; dsimp only [a, b] at this; omega
  have hab_disj : ∀ t1 t2 : Fin k, t1 ≠ t2 →
      a t1 ≠ a t2 ∧ a t1 ≠ b t2 ∧ b t1 ≠ a t2 ∧ b t1 ≠ b t2 := by
    intro t1 t2 hne
    refine ⟨fun h => hne (Fin.ext (by simpa [a] using congrArg Fin.val h)),
            fun h => by have := congrArg Fin.val h; dsimp only [a, b] at this; omega,
            fun h => by have := congrArg Fin.val h; dsimp only [a, b] at this; omega,
            fun h => ?_⟩
    have hv := congrArg Fin.val h
    dsimp only [b] at hv
    have hρ : ρ ⟨t1.1, by omega⟩ = ρ ⟨t2.1, by omega⟩ := Fin.ext (by omega)
    have ht := ρ.injective hρ
    exact hne (Fin.ext (by simpa using congrArg Fin.val ht))
  have hsgn_props : ∀ (L : List (Fin k)), L.Nodup →
      (∀ t ∈ L, sgnOf L (a t) = (if x t then b t else a t) ∧ sgnOf L (b t) = (if x t then a t else b t)) ∧
      (∀ y : Fin n, (∀ t ∈ L, y ≠ a t ∧ y ≠ b t) → sgnOf L y = y) ∧
      Equiv.Perm.sign (sgnOf L) = (-1 : ℤˣ) ^ (L.filter (fun t => x t)).length := by
    intro L hnod
    induction L using List.reverseRecOn with
    | nil =>
      refine ⟨fun _ h => by simp at h, fun _ _ => rfl, by simp [sgnOf]⟩
    | append_singleton L t0 ih =>
      have hnodL : L.Nodup := (List.nodup_append.mp hnod).1
      have ht0_notL : t0 ∉ L := fun h => by
        have hdisj := (List.nodup_append.mp hnod).2.2 t0 h t0 (by simp)
        exact hdisj rfl
      obtain ⟨ih_in, ih_out, ih_sign⟩ := ih hnodL
      rw [hfold_append L t0]
      refine ⟨?_, ?_, ?_⟩
      · intro t ht
        rcases List.mem_append.mp ht with htL | ht0
        · have hne : t ≠ t0 := fun h => ht0_notL (h ▸ htL)
          obtain ⟨h1, h2, h3, h4⟩ := hab_disj t t0 hne
          change sgnOf L ((if x t0 then Equiv.swap (a t0) (b t0) else 1) (a t)) = _ ∧
                 sgnOf L ((if x t0 then Equiv.swap (a t0) (b t0) else 1) (b t)) = _
          by_cases hx0 : x t0 = true
          · simp only [hx0, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4]
            exact ih_in t htL
          · simp only [hx0, ↓reduceIte, Equiv.Perm.one_apply]
            exact ih_in t htL
        · have hteq : t = t0 := by simpa using ht0
          subst hteq
          have ha_out : ∀ t' ∈ L, a t ≠ a t' ∧ a t ≠ b t' := fun t' ht' =>
            let h := hab_disj t t' (fun h => ht0_notL (h ▸ ht')); ⟨h.1, h.2.1⟩
          have hb_out : ∀ t' ∈ L, b t ≠ a t' ∧ b t ≠ b t' := fun t' ht' =>
            let h := hab_disj t t' (fun h => ht0_notL (h ▸ ht')); ⟨h.2.2.1, h.2.2.2⟩
          change sgnOf L ((if x t then Equiv.swap (a t) (b t) else 1) (a t)) = _ ∧
                 sgnOf L ((if x t then Equiv.swap (a t) (b t) else 1) (b t)) = _
          by_cases hxt : x t = true
          · simp only [hxt, ↓reduceIte, Equiv.swap_apply_left, Equiv.swap_apply_right]
            exact ⟨ih_out (b t) hb_out, ih_out (a t) ha_out⟩
          · simp only [hxt, ↓reduceIte, Equiv.Perm.one_apply]
            exact ⟨ih_out (a t) ha_out, ih_out (b t) hb_out⟩
      · intro y hy
        change sgnOf L ((if x t0 then Equiv.swap (a t0) (b t0) else 1) y) = y
        have hy0 := hy t0 (by simp)
        have hyL : ∀ t ∈ L, y ≠ a t ∧ y ≠ b t := fun t ht => hy t (List.mem_append_left _ ht)
        by_cases hx0 : x t0 = true
        · simp only [hx0, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne hy0.1 hy0.2]
          exact ih_out y hyL
        · simp only [hx0, ↓reduceIte, Equiv.Perm.one_apply]
          exact ih_out y hyL
      · rw [map_mul, ih_sign, List.filter_append]
        by_cases hx0 : x t0 = true
        · simp [hx0, Equiv.Perm.sign_swap (hab_ne t0), pow_succ]
        · have hx0f : x t0 = false := Bool.eq_false_iff.mpr hx0
          simp [hx0f]
  obtain ⟨hsw_in, hsw_out, hsw_sign⟩ := hsgn_props (List.finRange k) (List.nodup_finRange k)
  have hbase_a : ∀ t : Fin k, cubeBase n ρ γ π (a t) = c t := fun t => by
    change cubeBaseFwd n ρ γ π (a t) = c t
    have ht : t.1 < n / 2 := t.2
    simp [cubeBaseFwd, a, c, ht]
  have hbase_b : ∀ t : Fin k, cubeBase n ρ γ π (b t) = d t := fun t => by
    change cubeBaseFwd n ρ γ π (b t) = d t
    have hnotlt : ¬ (n / 2 + (ρ ⟨t.1, by omega⟩).1 < n / 2) := by omega
    dsimp only [cubeBaseFwd, b, d, k]
    rw [dif_neg hnotlt]
    have hρinv : ρ.symm ⟨n / 2 + (ρ ⟨t.1, by omega⟩).1 - n / 2, by omega⟩ = ⟨t.1, by omega⟩ := by
      have hsub : (⟨n / 2 + (ρ ⟨t.1, by omega⟩).1 - n / 2, by omega⟩ : Fin (n - n / 2)) = ρ ⟨t.1, by omega⟩ := by
        ext; simp
      rw [hsub, Equiv.symm_apply_apply]
    rw [hρinv]
    have ht : t.1 < n / 2 := t.2
    simp [cubeBaseAt, ht]
  have hbase_u : ∀ u : Fin (n - k), k ≤ u.1 →
      cubeBase n ρ γ π ⟨k + (ρ u).1, by have := (ρ u).2; omega⟩ =
        ⟨k + (γ u).1, by have := (γ u).2; omega⟩ := fun u hu => by
    change cubeBaseFwd n ρ γ π ⟨n / 2 + (ρ u).1, _⟩ = _
    have hnotlt : ¬ (n / 2 + (ρ u).1 < n / 2) := by omega
    dsimp only [cubeBaseFwd, k]
    rw [dif_neg hnotlt]
    have hρinv : ρ.symm ⟨n / 2 + (ρ u).1 - n / 2, by omega⟩ = u := by
      have hsub : (⟨n / 2 + (ρ u).1 - n / 2, by omega⟩ : Fin (n - n / 2)) = ρ u := by ext; simp
      rw [hsub, Equiv.symm_apply_apply]
    rw [hρinv]
    have hnotu : ¬ (u.1 < n / 2) := by omega
    simp [cubeBaseAt, hnotu]
  refine ⟨fun t => ?_, fun u hu => ?_, ?_⟩
  · have h1 := hsw_in t (List.mem_finRange t)
    change cubeBase n ρ γ π (sgnOf (List.finRange k) (a t)) = _ ∧
           cubeBase n ρ γ π (sgnOf (List.finRange k) (b t)) = _
    rw [h1.1, h1.2]
    split_ifs <;> simp [hbase_a, hbase_b]
  · change cubeBase n ρ γ π (sgnOf (List.finRange k) ⟨k + (ρ u).1, _⟩) = _
    have hout : sgnOf (List.finRange k) ⟨k + (ρ u).1, by have := (ρ u).2; omega⟩ =
        ⟨k + (ρ u).1, by have := (ρ u).2; omega⟩ := by
      apply hsw_out
      intro t _
      refine ⟨fun h => by have := congrArg Fin.val h; dsimp only [a] at this; omega, fun h => ?_⟩
      have hv := congrArg Fin.val h; dsimp only [b] at hv
      have hρ : ρ u = ρ ⟨t.1, by omega⟩ := Fin.ext (by omega)
      have := congrArg Fin.val (ρ.injective hρ)
      dsimp only at this; omega
    rw [hout, hbase_u u hu]
  · change Equiv.Perm.sign (cubeBase n ρ γ π * sgnOf (List.finRange k)) = _
    have hlen : ((List.finRange k).filter (fun t => x t)).length =
        (Finset.univ.filter (fun t : Fin k => x t = true)).card := by
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange k).filter _)]
      congr 1; ext t; simp
    rw [map_mul, hsw_sign, hlen]

private lemma card_cubes_covering (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    let k := n / 2
    let r := n - k
    let h := (Finset.univ.filter (fun t : Fin k => k ≤ (σ ⟨t.1, by omega⟩).1)).card
    (Finset.univ.filter (fun p : Equiv.Perm (Fin r) × Equiv.Perm (Fin r) × Equiv.Perm (Fin k) =>
      ∃ x : Fin k → Bool, cubeEval n p.1 p.2.1 p.2.2 x = σ)).card =
      (r - h).factorial * h.factorial := by
  classical
  intro k r h

  let xσ : Fin k → Bool := fun t => decide (k ≤ (σ ⟨t.1, by omega⟩).1)
  let H1 : Finset (Fin k) := Finset.univ.filter (fun t => k ≤ (σ ⟨t.1, by omega⟩).1)
  let H0 : Finset (Fin k) := Finset.univ.filter (fun t => (σ ⟨t.1, by omega⟩).1 < k)

  let R1 : Finset (Fin r) := Finset.univ.filter (fun v => (σ ⟨k + v.1, by omega⟩).1 < k)
  let R0 : Finset (Fin r) := Finset.univ.filter (fun v => k ≤ (σ ⟨k + v.1, by omega⟩).1)
  have hH1_card : H1.card = h := rfl
  have hR1_card : R1.card = h := by

    have h1 : R1.card = (Finset.univ.filter (fun j : Fin k => k ≤ (σ.symm ⟨j.1, by omega⟩).1)).card := by
      refine Finset.card_bij (fun v hv => ⟨(σ ⟨k + v.1, by omega⟩).1, (Finset.mem_filter.mp hv).2⟩) ?_ ?_ ?_
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hEq : (⟨(σ ⟨k + v.1, by omega⟩).1, by have := (Finset.mem_filter.mp hv).2; omega⟩ : Fin n) =
            σ ⟨k + v.1, by omega⟩ := by ext; rfl
        rw [hEq, Equiv.symm_apply_apply]; dsimp only; omega
      · intro v1 _ v2 _ hEq
        have hv : (σ ⟨k + v1.1, by omega⟩).1 = (σ ⟨k + v2.1, by omega⟩).1 := by
          simpa using congrArg Fin.val hEq
        have := congrArg Fin.val (σ.injective (Fin.ext hv))
        ext; dsimp only at this; omega
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        let w := σ.symm ⟨j.1, by omega⟩
        refine ⟨⟨w.1 - k, by omega⟩, ?_, ?_⟩
        · simp only [R1, Finset.mem_filter, Finset.mem_univ, true_and]
          have hw : (⟨k + (w.1 - k), by omega⟩ : Fin n) = w := by ext; dsimp only; omega
          rw [hw, Equiv.apply_symm_apply]; exact j.2
        · ext; dsimp only
          have hw : (⟨k + (w.1 - k), by omega⟩ : Fin n) = w := by ext; dsimp only; omega
          rw [hw, Equiv.apply_symm_apply]
    have h2 : (Finset.univ.filter (fun j : Fin k => (σ.symm ⟨j.1, by omega⟩).1 < k)).card = H0.card := by
      refine Finset.card_bij (fun j hj => ⟨(σ.symm ⟨j.1, by omega⟩).1, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_
      · intro j hj
        simp only [H0, Finset.mem_filter, Finset.mem_univ, true_and]
        have hw : (⟨(σ.symm ⟨j.1, by omega⟩).1, by have := (Finset.mem_filter.mp hj).2; omega⟩ : Fin n) =
            σ.symm ⟨j.1, by omega⟩ := by ext; rfl
        rw [hw, Equiv.apply_symm_apply]; exact j.2
      · intro j1 _ j2 _ hEq
        have hv : (σ.symm ⟨j1.1, by omega⟩).1 = (σ.symm ⟨j2.1, by omega⟩).1 := by
          simpa using congrArg Fin.val hEq
        have := congrArg Fin.val (σ.symm.injective (Fin.ext hv))
        ext; dsimp only at this; omega
      · intro t ht
        simp only [H0, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        refine ⟨⟨(σ ⟨t.1, by omega⟩).1, ht⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hw : (⟨(σ ⟨t.1, by omega⟩).1, by omega⟩ : Fin n) = σ ⟨t.1, by omega⟩ := by ext; rfl
          rw [hw, Equiv.symm_apply_apply]; exact t.2
        · ext; dsimp only
          have hw : (⟨(σ ⟨t.1, by omega⟩).1, by omega⟩ : Fin n) = σ ⟨t.1, by omega⟩ := by ext; rfl
          rw [hw, Equiv.symm_apply_apply]
    have htot1 := card_filter_add_not
      (Finset.univ : Finset (Fin k)) (fun j : Fin k => k ≤ (σ.symm ⟨j.1, by omega⟩).1)
    have htot2 := card_filter_add_not
      (Finset.univ : Finset (Fin k)) (fun t : Fin k => k ≤ (σ ⟨t.1, by omega⟩).1)
    have hneg1 : (Finset.univ.filter (fun j : Fin k => ¬ k ≤ (σ.symm ⟨j.1, by omega⟩).1)) =
        Finset.univ.filter (fun j : Fin k => (σ.symm ⟨j.1, by omega⟩).1 < k) := by
      ext j; simp
    have hneg2 : (Finset.univ.filter (fun t : Fin k => ¬ k ≤ (σ ⟨t.1, by omega⟩).1)) = H0 := by
      ext t; simp [H0]
    rw [hneg1, h2] at htot1
    rw [hneg2] at htot2
    omega
  have hR0_card : R0.card = r - h := by
    have htot := card_filter_add_not
      (Finset.univ : Finset (Fin r)) (fun v => (σ ⟨k + v.1, by omega⟩).1 < k)
    have hneg : Finset.univ.filter (fun v : Fin r => ¬ (σ ⟨k + v.1, by omega⟩).1 < k) = R0 := by
      ext v; simp [R0]
    rw [hneg, Finset.card_univ, Fintype.card_fin] at htot
    change R1.card + R0.card = r at htot
    omega

  let dom1 : Finset (Fin r) := Finset.univ.filter (fun u : Fin r => ∃ hu : u.1 < k, k ≤ (σ ⟨u.1, by omega⟩).1)
  let dom0 : Finset (Fin r) := Finset.univ.filter (fun u : Fin r => ¬ ∃ hu : u.1 < k, k ≤ (σ ⟨u.1, by omega⟩).1)
  have hdom1_card : dom1.card = h := by
    refine Finset.card_bij (fun u hu => ⟨u.1, (Finset.mem_filter.mp hu).2.1⟩) ?_ ?_ ?_
    · intro u hu; simp [H1, (Finset.mem_filter.mp hu).2.2]
    · intro u1 _ u2 _ hEq; exact Fin.ext (by simpa using congrArg Fin.val hEq)
    · intro t ht
      refine ⟨⟨t.1, by omega⟩, ?_, by ext; rfl⟩
      simp only [dom1, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨t.2, (Finset.mem_filter.mp ht).2⟩
  have hdom0_card : dom0.card = r - h := by
    have htot := card_filter_add_not
      (Finset.univ : Finset (Fin r)) (fun u : Fin r => ∃ hu : u.1 < k, k ≤ (σ ⟨u.1, by omega⟩).1)
    rw [Finset.card_univ, Fintype.card_fin] at htot
    change dom1.card + dom0.card = r at htot
    omega
  let goodRho : Finset (Equiv.Perm (Fin r)) :=
    Finset.univ.filter (fun ρ => ∀ u : Fin r, u ∈ dom1 ↔ ρ u ∈ R1)

  have huniq : ∀ ρ : Equiv.Perm (Fin r),
      (∃ (γ : Equiv.Perm (Fin r)) (π : Equiv.Perm (Fin k)) (x : Fin k → Bool), cubeEval n ρ γ π x = σ) ↔
      ρ ∈ goodRho := by
    intro ρ
    constructor
    · rintro ⟨γ, π, x, hEq⟩
      obtain ⟨hab, hu_fix, _⟩ := cubeEval_apply_and_sign n ρ γ π x
      dsimp only at hab hu_fix
      rw [hEq] at hab hu_fix
      simp only [goodRho, Finset.mem_filter, Finset.mem_univ, true_and]
      intro u
      by_cases huk : u.1 < k
      · let t : Fin k := ⟨u.1, huk⟩
        obtain ⟨ha, hb⟩ := hab t
        have hu_eq : (⟨n / 2 + (ρ ⟨t.1, by omega⟩).1, by have := (ρ ⟨t.1, by omega⟩).2; omega⟩ : Fin n) =
            ⟨k + (ρ u).1, by have := (ρ u).2; omega⟩ := rfl
        rw [hu_eq] at hb
        simp only [dom1, R1, Finset.mem_filter, Finset.mem_univ, true_and]
        cases hxt : x t <;> simp only [hxt, Bool.false_eq_true, ↓reduceIte] at ha hb
        · constructor
          · rintro ⟨hu', hc⟩
            have h1 : (⟨u.1, by omega⟩ : Fin n) = ⟨t.1, by have := t.2; omega⟩ := rfl
            rw [h1, ha] at hc
            dsimp only at hc
            have hpi := (π t).2; omega
          · intro hc
            rw [hb] at hc; simp only [k] at hc; omega
        · constructor
          · intro _
            rw [hb]; exact (π t).2
          · intro _
            refine ⟨huk, ?_⟩
            have h1 : (⟨u.1, by omega⟩ : Fin n) = ⟨t.1, by have := t.2; omega⟩ := rfl
            rw [h1, ha]; simp only [k]; omega
      · have hnot1 : u ∉ dom1 := by
          simp only [dom1, Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
          intro hu; omega
        have hnotR1 : ρ u ∉ R1 := by
          have hfix := hu_fix u (by omega)
          simp only [R1, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
          rw [hfix]; dsimp only; omega
        simp [hnot1, hnotR1]
    · intro hρ
      have hiff := (Finset.mem_filter.mp hρ).2

      have hπ_lt : ∀ t : Fin k, (if xσ t then σ ⟨k + (ρ ⟨t.1, by omega⟩).1, by have := (ρ ⟨t.1, by omega⟩).2; omega⟩
          else σ ⟨t.1, by omega⟩).1 < k := by
        intro t
        by_cases hxt : xσ t = true
        · rw [if_pos hxt]
          have ht1 : (⟨t.1, by omega⟩ : Fin r) ∈ dom1 := by
            simp only [dom1, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨t.2, by simpa [xσ] using hxt⟩
          exact (Finset.mem_filter.mp ((hiff _).mp ht1)).2
        · rw [if_neg hxt]
          simp only [xσ, decide_eq_true_eq, not_le] at hxt
          exact hxt
      let πfun : Fin k → Fin k := fun t => ⟨(if xσ t then σ ⟨k + (ρ ⟨t.1, by omega⟩).1, by have := (ρ ⟨t.1, by omega⟩).2; omega⟩
        else σ ⟨t.1, by omega⟩).1, hπ_lt t⟩
      have hπ_inj : Function.Injective πfun := by
        intro t1 t2 hEq
        have hv : (if xσ t1 then σ ⟨k + (ρ ⟨t1.1, by omega⟩).1, by have := (ρ ⟨t1.1, by omega⟩).2; omega⟩ else σ ⟨t1.1, by omega⟩) =
            (if xσ t2 then σ ⟨k + (ρ ⟨t2.1, by omega⟩).1, by have := (ρ ⟨t2.1, by omega⟩).2; omega⟩ else σ ⟨t2.1, by omega⟩) :=
          Fin.ext (by simpa [πfun] using congrArg Fin.val hEq)
        split_ifs at hv with h1 h2
        · have hpre := congrArg Fin.val (σ.injective hv)
          dsimp only at hpre
          have hρeq := ρ.injective (Fin.ext (by omega : (ρ ⟨t1.1, by omega⟩).1 = (ρ ⟨t2.1, by omega⟩).1))
          exact Fin.ext (by simpa using congrArg Fin.val hρeq)
        · have hpre := congrArg Fin.val (σ.injective hv); dsimp only at hpre; omega
        · have hpre := congrArg Fin.val (σ.injective hv); dsimp only at hpre; omega
        · have hpre := congrArg Fin.val (σ.injective hv); exact Fin.ext (by simpa using hpre)
      let π : Equiv.Perm (Fin k) := Equiv.ofBijective πfun (Finite.injective_iff_bijective.mp hπ_inj)
      let valγIn (t : Fin k) : Fin n :=
        if xσ t then σ ⟨t.1, by omega⟩ else σ ⟨k + (ρ ⟨t.1, by omega⟩).1, by have := (ρ ⟨t.1, by omega⟩).2; omega⟩
      let valγ (u : Fin r) : Fin n :=
        if hu : u.1 < k then valγIn (π.symm ⟨u.1, hu⟩) else σ ⟨k + (ρ u).1, by have := (ρ u).2; omega⟩
      have hγ_ge : ∀ u : Fin r, k ≤ (valγ u).1 := by
        intro u
        by_cases hu : u.1 < k
        · dsimp only [valγ]; rw [dif_pos hu]
          let t := π.symm ⟨u.1, hu⟩
          change k ≤ (valγIn t).1
          dsimp only [valγIn]
          by_cases hxt : xσ t = true
          · rw [if_pos hxt]; simpa [xσ] using hxt
          · rw [if_neg hxt]
            have hnot1 : (⟨t.1, by omega⟩ : Fin r) ∉ dom1 := by
              simp only [dom1, Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
              intro _; simp only [xσ, decide_eq_true_eq] at hxt; exact hxt
            have hnotR1 : ρ ⟨t.1, by omega⟩ ∉ R1 := fun hr => hnot1 ((hiff _).mpr hr)
            simp only [R1, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnotR1
            exact hnotR1
        · dsimp only [valγ]; rw [dif_neg hu]
          have hnot1 : u ∉ dom1 := by
            simp only [dom1, Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
            intro hlt; omega
          have hnotR1 : ρ u ∉ R1 := fun hr => hnot1 ((hiff u).mpr hr)
          simp only [R1, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnotR1
          exact hnotR1
      let γfun : Fin r → Fin r := fun u => ⟨(valγ u).1 - k, by have := (valγ u).2; omega⟩
      have hγ_inj : Function.Injective γfun := by
        intro u1 u2 hEq
        have hv1 := hγ_ge u1
        have hv2 := hγ_ge u2
        have hv : valγ u1 = valγ u2 := by
          apply Fin.ext
          have := congrArg Fin.val hEq
          dsimp only [γfun] at this
          omega
        have hpre := σ.injective
        by_cases h1 : u1.1 < k <;> by_cases h2 : u2.1 < k
        · dsimp only [valγ, valγIn] at hv
          simp only [h1, h2, ↓reduceDIte] at hv
          split_ifs at hv with hx1 hx2
          · have heq := congrArg Fin.val (hpre hv); dsimp only at heq
            have ht : π.symm ⟨u1.1, h1⟩ = π.symm ⟨u2.1, h2⟩ := Fin.ext heq
            exact Fin.ext (by simpa using congrArg Fin.val (π.symm.injective ht))
          · have heq := congrArg Fin.val (hpre hv); dsimp only at heq; omega
          · have heq := congrArg Fin.val (hpre hv); dsimp only at heq; omega
          · have heq := congrArg Fin.val (hpre hv); dsimp only at heq
            have hρeq := ρ.injective (Fin.ext (by omega : (ρ ⟨(π.symm ⟨u1.1, h1⟩).1, by omega⟩).1 =
              (ρ ⟨(π.symm ⟨u2.1, h2⟩).1, by omega⟩).1))
            have ht : π.symm ⟨u1.1, h1⟩ = π.symm ⟨u2.1, h2⟩ := Fin.ext (by simpa using congrArg Fin.val hρeq)
            exact Fin.ext (by simpa using congrArg Fin.val (π.symm.injective ht))
        · dsimp only [valγ, valγIn] at hv
          simp only [h1, h2, ↓reduceDIte] at hv
          split_ifs at hv with hx1
          · have heq := congrArg Fin.val (hpre hv); dsimp only at heq; omega
          · have heq := congrArg Fin.val (hpre hv); dsimp only at heq
            have hρeq := congrArg Fin.val (ρ.injective (Fin.ext (by omega : (ρ ⟨(π.symm ⟨u1.1, h1⟩).1, by omega⟩).1 = (ρ u2).1)))
            dsimp only at hρeq; omega
        · dsimp only [valγ, valγIn] at hv
          simp only [h1, h2, ↓reduceDIte] at hv
          split_ifs at hv with hx2
          · have heq := congrArg Fin.val (hpre hv); dsimp only at heq; omega
          · have heq := congrArg Fin.val (hpre hv); dsimp only at heq
            have hρeq := congrArg Fin.val (ρ.injective (Fin.ext (by omega : (ρ u1).1 = (ρ ⟨(π.symm ⟨u2.1, h2⟩).1, by omega⟩).1)))
            dsimp only at hρeq; omega
        · dsimp only [valγ] at hv
          simp only [h1, h2, ↓reduceDIte] at hv
          have heq := congrArg Fin.val (hpre hv); dsimp only at heq
          exact ρ.injective (Fin.ext (by omega))
      let γ : Equiv.Perm (Fin r) := Equiv.ofBijective γfun (Finite.injective_iff_bijective.mp hγ_inj)
      refine ⟨γ, π, xσ, ?_⟩
      obtain ⟨hab, hu_fix, _⟩ := cubeEval_apply_and_sign n ρ γ π xσ
      dsimp only at hab hu_fix
      ext i
      by_cases hi : i.1 < k
      · let t : Fin k := ⟨i.1, hi⟩
        have h1 := (hab t).1
        have hti : (⟨t.1, by omega⟩ : Fin n) = i := by ext; rfl
        rw [hti] at h1
        rw [h1]
        by_cases hxt : xσ t = true
        · simp only [hxt, ↓reduceIte]
          change k + (γfun ⟨(π t).1, by have := (π t).2; omega⟩).1 = (σ i).1
          have hplt : (π t).1 < k := (π t).2
          have hinv : π.symm ⟨(π t).1, hplt⟩ = t := by
            have : (⟨(π t).1, hplt⟩ : Fin k) = π t := by ext; rfl
            rw [this, Equiv.symm_apply_apply]
          have hval : valγ ⟨(π t).1, by have := (π t).2; omega⟩ = σ i := by
            dsimp only [valγ]
            rw [dif_pos hplt, hinv]
            simp [valγIn, hxt, hti]
          dsimp only [γfun]
          rw [hval]
          have hge : k ≤ (σ i).1 := by simpa [xσ, hti] using hxt
          omega
        · simp only [hxt, ↓reduceIte]
          change (πfun t).1 = (σ i).1
          simp [πfun, hxt, hti]
      · let v : Fin r := ⟨i.1 - k, by omega⟩
        let u := ρ.symm v
        have hru : k + (ρ u).1 = i.1 := by rw [Equiv.apply_symm_apply]; dsimp only [v]; omega
        have hi_eq : (⟨k + (ρ u).1, by have := (ρ u).2; omega⟩ : Fin n) = i := Fin.ext hru
        by_cases hu : u.1 < k
        · let t : Fin k := ⟨u.1, hu⟩
          have h1 := (hab t).2
          have htu : (⟨t.1, by omega⟩ : Fin r) = u := by ext; rfl
          have hbi_eq : (⟨n / 2 + (ρ ⟨t.1, by omega⟩).1, by have := (ρ ⟨t.1, by omega⟩).2; omega⟩ : Fin n) = i := by
            ext; dsimp only [k] at hru ⊢; rw [htu]; exact hru
          rw [hbi_eq] at h1
          rw [h1]
          by_cases hxt : xσ t = true
          · simp only [hxt, ↓reduceIte]
            change (πfun t).1 = (σ i).1
            simp [πfun, hxt, htu, hi_eq]
          · simp only [hxt, ↓reduceIte]
            change k + (γfun ⟨(π t).1, by have := (π t).2; omega⟩).1 = (σ i).1
            have hplt : (π t).1 < k := (π t).2
            have hinv : π.symm ⟨(π t).1, hplt⟩ = t := by
              have : (⟨(π t).1, hplt⟩ : Fin k) = π t := by ext; rfl
              rw [this, Equiv.symm_apply_apply]
            have hge := hγ_ge ⟨(π t).1, by have := (π t).2; omega⟩
            have hval : valγ ⟨(π t).1, by have := (π t).2; omega⟩ = σ i := by
              dsimp only [valγ]
              rw [dif_pos hplt, hinv]
              simp only [valγIn, hxt, ↓reduceIte]
              exact congrArg σ (Fin.ext (by simpa [k] using congrArg Fin.val hbi_eq))
            dsimp only [γfun]
            rw [hval] at hge ⊢
            omega
        · have h1 := hu_fix u (by omega)
          rw [hi_eq] at h1
          rw [h1]
          change k + (γfun u).1 = (σ i).1
          have hge := hγ_ge u
          have hval : valγ u = σ i := by
            dsimp only [valγ]; rw [dif_neg hu, hi_eq]
          dsimp only [γfun]
          rw [hval] at hge ⊢
          omega

  have huniq_gp : ∀ (ρ : Equiv.Perm (Fin r)) (γ1 γ2 : Equiv.Perm (Fin r))
      (π1 π2 : Equiv.Perm (Fin k)) (x1 x2 : Fin k → Bool),
      cubeEval n ρ γ1 π1 x1 = σ → cubeEval n ρ γ2 π2 x2 = σ → γ1 = γ2 ∧ π1 = π2 := by
    intro ρ γ1 γ2 π1 π2 x1 x2 h1 h2
    obtain ⟨hab1, hu1, _⟩ := cubeEval_apply_and_sign n ρ γ1 π1 x1
    obtain ⟨hab2, hu2, _⟩ := cubeEval_apply_and_sign n ρ γ2 π2 x2
    dsimp only at hab1 hu1 hab2 hu2
    rw [h1] at hab1 hu1; rw [h2] at hab2 hu2
    have hx_eq : x1 = x2 := by
      ext t
      have ha1 := (hab1 t).1; have ha2 := (hab2 t).1
      have hEq := ha1.symm.trans ha2
      cases hx1 : x1 t <;> cases hx2 : x2 t <;> simp only [hx1, hx2, Bool.false_eq_true, ↓reduceIte] at hEq
      · rfl
      · exfalso; have := congrArg Fin.val hEq; dsimp only at this; omega
      · exfalso; have := congrArg Fin.val hEq; dsimp only at this; omega
      · rfl
    subst hx_eq
    have hπ_eq : π1 = π2 := by
      ext t
      cases hxt : x1 t
      · have := ((hab1 t).1.symm.trans (hab2 t).1)
        simp only [hxt, Bool.false_eq_true, ↓reduceIte] at this
        simpa using congrArg Fin.val this
      · have := ((hab1 t).2.symm.trans (hab2 t).2)
        simp only [hxt, ↓reduceIte] at this
        simpa using congrArg Fin.val this
    subst hπ_eq
    refine ⟨?_, rfl⟩
    ext u
    by_cases hu : u.1 < k
    · let t := π1.symm ⟨u.1, hu⟩
      have hπt : (⟨(π1 t).1, by have := (π1 t).2; omega⟩ : Fin r) = u := by
        ext; dsimp only [t]; simp
      cases hxt : x1 t
      · have := ((hab1 t).2.symm.trans (hab2 t).2)
        simp only [hxt, Bool.false_eq_true, ↓reduceIte, hπt] at this
        have hv := congrArg Fin.val this; dsimp only at hv; omega
      · have := ((hab1 t).1.symm.trans (hab2 t).1)
        simp only [hxt, ↓reduceIte, hπt] at this
        have hv := congrArg Fin.val this; dsimp only at hv; omega
    · have := (hu1 u (by omega)).symm.trans (hu2 u (by omega))
      have hv := congrArg Fin.val this; dsimp only at hv; omega

  have hcard_eq : (Finset.univ.filter (fun p : Equiv.Perm (Fin r) × Equiv.Perm (Fin r) × Equiv.Perm (Fin k) =>
      ∃ x : Fin k → Bool, cubeEval n p.1 p.2.1 p.2.2 x = σ)).card = goodRho.card := by
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hp).2
      exact (huniq p.1).mp ⟨p.2.1, p.2.2, x, hx⟩
    · intro p1 hp1 p2 hp2 hρeq
      obtain ⟨x1, hx1⟩ := (Finset.mem_filter.mp hp1).2
      obtain ⟨x2, hx2⟩ := (Finset.mem_filter.mp hp2).2
      rcases p1 with ⟨ρ1, γ1, π1⟩; rcases p2 with ⟨ρ2, γ2, π2⟩
      dsimp only at hρeq; subst hρeq
      obtain ⟨rfl, rfl⟩ := huniq_gp ρ1 γ1 γ2 π1 π2 x1 x2 hx1 hx2
      rfl
    · intro ρ hρ
      obtain ⟨γ, π, x, hx⟩ := (huniq ρ).mpr hρ
      exact ⟨(ρ, γ, π), Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx⟩, rfl⟩
  rw [hcard_eq]

  have hbij : Nonempty ({ ρ : Equiv.Perm (Fin r) // ρ ∈ goodRho } ≃
      (({ u // u ∈ dom1 } ≃ { v // v ∈ R1 }) × ({ u // u ∈ dom0 } ≃ { v // v ∈ R0 }))) := by
    let toP : { ρ : Equiv.Perm (Fin r) // ρ ∈ goodRho } →
        ({ u // u ∈ dom1 } ≃ { v // v ∈ R1 }) × ({ u // u ∈ dom0 } ≃ { v // v ∈ R0 }) :=
      fun ⟨ρ, hρ⟩ =>
        have hiff := (Finset.mem_filter.mp hρ).2
        (⟨fun u => ⟨ρ u.1, (hiff u.1).mp u.2⟩,
          fun v => ⟨ρ.symm v.1, (hiff (ρ.symm v.1)).mpr (by rw [ρ.apply_symm_apply]; exact v.2)⟩,
          fun u => Subtype.ext (ρ.symm_apply_apply u.1),
          fun v => Subtype.ext (ρ.apply_symm_apply v.1)⟩,
         ⟨fun u => ⟨ρ u.1, by
            have hnot1 : u.1 ∉ dom1 := by
              have hu0 := (Finset.mem_filter.mp u.2).2
              simp only [dom1, Finset.mem_filter, Finset.mem_univ, true_and]
              exact hu0
            have hnotR1 : ρ u.1 ∉ R1 := fun hr => hnot1 ((hiff u.1).mpr hr)
            simp only [R1, R0, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnotR1 ⊢
            exact hnotR1⟩,
          fun v => ⟨ρ.symm v.1, by
            have hnotR1 : v.1 ∉ R1 := by
              have hv := (Finset.mem_filter.mp v.2).2
              simp [R1]; omega
            have hnot1 : ρ.symm v.1 ∉ dom1 := fun hd => hnotR1 (by simpa using (hiff (ρ.symm v.1)).mp hd)
            simp only [dom1, dom0, Finset.mem_filter, Finset.mem_univ, true_and] at hnot1 ⊢
            exact hnot1⟩,
          fun u => Subtype.ext (ρ.symm_apply_apply u.1),
          fun v => Subtype.ext (ρ.apply_symm_apply v.1)⟩)
    let ofP : ({ u // u ∈ dom1 } ≃ { v // v ∈ R1 }) × ({ u // u ∈ dom0 } ≃ { v // v ∈ R0 }) →
        { ρ : Equiv.Perm (Fin r) // ρ ∈ goodRho } :=
      fun ⟨e1, e2⟩ =>
        let fwd : Fin r → Fin r := fun u =>
          if h : u ∈ dom1 then (e1 ⟨u, h⟩).1 else (e2 ⟨u, by
            simp only [dom1, dom0, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢; exact h⟩).1
        let bwd : Fin r → Fin r := fun v =>
          if h : v ∈ R1 then (e1.symm ⟨v, h⟩).1 else (e2.symm ⟨v, by
            simp only [R1, R0, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at h ⊢; exact h⟩).1
        let ρ : Equiv.Perm (Fin r) :=
          ⟨fwd, bwd,
           fun u => by
             dsimp only [fwd, bwd]
             split_ifs with h1 h2 h3
             · exact congrArg Subtype.val (e1.symm_apply_apply ⟨u, h1⟩)
             · exact (h2 (e1 ⟨u, h1⟩).2).elim
             · exfalso
               have hu0 : u ∈ dom0 := by
                 simp only [dom1, dom0, Finset.mem_filter, Finset.mem_univ, true_and] at h1 ⊢; exact h1
               have hr0 := (Finset.mem_filter.mp (e2 ⟨u, hu0⟩).2).2
               have hr1 := (Finset.mem_filter.mp h3).2
               omega
             · exact congrArg Subtype.val (e2.symm_apply_apply _),
           fun v => by
             dsimp only [fwd, bwd]
             split_ifs with h1 h2 h3
             · exact congrArg Subtype.val (e1.apply_symm_apply ⟨v, h1⟩)
             · exact (h2 (e1.symm ⟨v, h1⟩).2).elim
             · exfalso
               have hv0 : v ∈ R0 := by
                 simp only [R1, R0, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at h1 ⊢; exact h1
               have hd0 := (Finset.mem_filter.mp (e2.symm ⟨v, hv0⟩).2).2
               have hd1 := (Finset.mem_filter.mp h3).2
               exact hd0 hd1
             · exact congrArg Subtype.val (e2.apply_symm_apply _)⟩
        ⟨ρ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u => by
          change u ∈ dom1 ↔ fwd u ∈ R1
          dsimp only [fwd]
          split_ifs with h
          · simp [h, (e1 ⟨u, h⟩).2]
          · simp only [h, false_iff]
            intro hR1
            have hu0 : u ∈ dom0 := by
              simp only [dom1, dom0, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢; exact h
            have hr0 := (Finset.mem_filter.mp (e2 ⟨u, hu0⟩).2).2
            have hr1 := (Finset.mem_filter.mp hR1).2
            omega⟩⟩
    refine ⟨⟨toP, ofP, ?_, ?_⟩⟩
    · rintro ⟨ρ, _⟩; apply Subtype.ext; apply Equiv.ext; intro u
      change (if h : u ∈ dom1 then ρ u else ρ u) = ρ u
      split_ifs <;> rfl
    · rintro ⟨e1, e2⟩
      apply Prod.ext
      · ext ⟨u, hu⟩; simp [toP, ofP, hu]
      · ext ⟨u, hu⟩
        have hnot : u ∉ dom1 := by
          simp only [dom1, dom0, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; exact hu
        simp [toP, ofP, hnot]
  rw [← Fintype.card_coe, Fintype.card_congr hbij.some, Fintype.card_prod]
  have hc1 : Fintype.card ({ u // u ∈ dom1 } ≃ { v // v ∈ R1 }) = h.factorial := by
    have e := Fintype.equivOfCardEq (by simp [hdom1_card, hR1_card] : Fintype.card { u // u ∈ dom1 } = Fintype.card { v // v ∈ R1 })
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) e.symm), Fintype.card_perm, Fintype.card_coe, hdom1_card]
  have hc2 : Fintype.card ({ u // u ∈ dom0 } ≃ { v // v ∈ R0 }) = (r - h).factorial := by
    have e := Fintype.equivOfCardEq (by simp [hdom0_card, hR0_card] : Fintype.card { u // u ∈ dom0 } = Fintype.card { v // v ∈ R0 })
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) e.symm), Fintype.card_perm, Fintype.card_coe, hdom0_card]
  rw [hc1, hc2, mul_comm]

private def padVal (n : ℕ) (sbase : Bool) (idx : ℕ) : Bool :=

  let k := n / 2
  if idx = k + 1 then sbase else false

private def pairU (n : ℕ) (τ : Equiv.Perm (Fin (2 * ((n + 2) / 4 + 1))))
    (idx : Fin ((n + 2) / 4 + 1)) : Fin (2 * ((n + 2) / 4 + 1)) :=
  τ ⟨2 * idx.1, by omega⟩

private def pairV (n : ℕ) (τ : Equiv.Perm (Fin (2 * ((n + 2) / 4 + 1))))
    (idx : Fin ((n + 2) / 4 + 1)) : Fin (2 * ((n + 2) / 4 + 1)) :=
  τ ⟨2 * idx.1 + 1, by omega⟩

private def pairValid (n : ℕ) (sbase : Bool) (τ : Equiv.Perm (Fin (2 * ((n + 2) / 4 + 1))))
    (idx : Fin ((n + 2) / 4 + 1)) : Bool :=
  let u := pairU n τ idx; let v := pairV n τ idx
  if n / 2 < u.1 ∧ n / 2 < v.1 then decide (padVal n sbase u.1 = padVal n sbase v.1) else true

private def pairAllValid (n : ℕ) (sbase : Bool) (τ : Equiv.Perm (Fin (2 * ((n + 2) / 4 + 1)))) : Bool :=
  decide (∀ idx : Fin ((n + 2) / 4 + 1), pairValid n sbase τ idx = true)

private def pairIsFree (n : ℕ) (τ : Equiv.Perm (Fin (2 * ((n + 2) / 4 + 1))))
    (idx : Fin ((n + 2) / 4 + 1)) : Bool :=
  decide (pairU n τ idx ≤ ⟨n / 2, by omega⟩ ∧ pairV n τ idx ≤ ⟨n / 2, by omega⟩)

private def pairFreeSet (n : ℕ) (τ : Equiv.Perm (Fin (2 * ((n + 2) / 4 + 1)))) :
    Finset (Fin ((n + 2) / 4 + 1)) :=
  Finset.univ.filter (fun idx => pairIsFree n τ idx = true)

private lemma pairFreeSet_card_le (n : ℕ) (τ : Equiv.Perm (Fin (2 * ((n + 2) / 4 + 1)))) :
    (pairFreeSet n τ).card ≤ (n + 2) / 4 := by
  let k := n / 2
  let q := (n + 2) / 4
  let m := q + 1
  let idxPad : Fin m := ⟨(τ.symm ⟨k + 1, by omega⟩).1 / 2, by omega⟩
  have hnot_free : pairIsFree n τ idxPad = false := by
    simp only [pairIsFree, decide_eq_false_iff_not, not_and]
    intro h1 h2
    have hpos : (τ.symm ⟨k + 1, by omega⟩).1 = 2 * idxPad.1 ∨
        (τ.symm ⟨k + 1, by omega⟩).1 = 2 * idxPad.1 + 1 := by
      dsimp only [idxPad]; omega
    rcases hpos with he | ho
    · have : pairU n τ idxPad = ⟨k + 1, by omega⟩ := by
        dsimp only [pairU]
        have : (⟨2 * idxPad.1, by omega⟩ : Fin (2 * m)) = τ.symm ⟨k + 1, by omega⟩ := Fin.ext he.symm
        rw [this, Equiv.apply_symm_apply]
      rw [this] at h1; exact absurd h1 (by simp [Fin.le_iff_val_le_val, k])
    · have : pairV n τ idxPad = ⟨k + 1, by omega⟩ := by
        dsimp only [pairV]
        have : (⟨2 * idxPad.1 + 1, by omega⟩ : Fin (2 * m)) = τ.symm ⟨k + 1, by omega⟩ := Fin.ext ho.symm
        rw [this, Equiv.apply_symm_apply]
      rw [this] at h2; exact absurd h2 (by simp [Fin.le_iff_val_le_val, k])
  have hsub : pairFreeSet n τ ⊆ Finset.univ.erase idxPad := by
    intro idx hidx
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro heq; subst heq
    have := (Finset.mem_filter.mp hidx).2
    rw [hnot_free] at this; cases this
  have hc := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hc
  omega

private noncomputable def pairFreeEquiv (n : ℕ) (τ : Equiv.Perm (Fin (2 * ((n + 2) / 4 + 1)))) :
    { idx : Fin ((n + 2) / 4 + 1) // idx ∈ pairFreeSet n τ } ≃ Fin (pairFreeSet n τ).card :=
  (Fintype.equivFin { idx : Fin ((n + 2) / 4 + 1) // idx ∈ pairFreeSet n τ }).trans
    (finCongr (Fintype.card_coe (pairFreeSet n τ)))

private noncomputable def pairFreeSlot (n : ℕ) (τ : Equiv.Perm (Fin (2 * ((n + 2) / 4 + 1))))
    (idx : Fin ((n + 2) / 4 + 1)) : Option (Fin ((n + 2) / 4)) :=
  if h : idx ∈ pairFreeSet n τ then
    some ⟨(pairFreeEquiv n τ ⟨idx, h⟩).1, lt_of_lt_of_le (pairFreeEquiv n τ ⟨idx, h⟩).2 (pairFreeSet_card_le n τ)⟩
  else none

private def pairFixedVal (n : ℕ) (sbase : Bool) (τ : Equiv.Perm (Fin (2 * ((n + 2) / 4 + 1))))
    (idx : Fin ((n + 2) / 4 + 1)) : Bool :=
  if n / 2 < (pairU n τ idx).1 then padVal n sbase (pairU n τ idx).1
  else padVal n sbase (pairV n τ idx).1

private def pairOfBit (n : ℕ) (τ : Equiv.Perm (Fin (2 * ((n + 2) / 4 + 1))))
    (i : Fin (2 * ((n + 2) / 4 + 1))) : Fin ((n + 2) / 4 + 1) :=
  ⟨(τ.symm i).1 / 2, by omega⟩

private noncomputable def pairBitVal (n : ℕ) (sbase : Bool) (τ : Equiv.Perm (Fin (2 * ((n + 2) / 4 + 1))))
    (y : Fin ((n + 2) / 4) → Bool) (i : Fin (2 * ((n + 2) / 4 + 1))) : Bool :=
  match pairFreeSlot n τ (pairOfBit n τ i) with
  | some t => y t
  | none => pairFixedVal n sbase τ (pairOfBit n τ i)

private noncomputable def pairXOf (n : ℕ) (sbase : Bool) (τ : Equiv.Perm (Fin (2 * ((n + 2) / 4 + 1))))
    (y : Fin ((n + 2) / 4) → Bool) : Fin (n / 2) → Bool :=
  fun t => pairBitVal n sbase τ y ⟨t.1, by omega⟩

open Classical in
private noncomputable def pieceOfCubePair (n : ℕ) (ρ γ : Equiv.Perm (Fin (n - n / 2)))
    (π : Equiv.Perm (Fin (n / 2)))
    (τ : Equiv.Perm (Fin (2 * ((n + 2) / 4 + 1)))) : Piece n ((n + 2) / 4) :=
  let k := n / 2
  let r := n - k
  let q := (n + 2) / 4
  let m := q + 1
  let sbase : Bool := decide (Equiv.Perm.sign (cubeBase n ρ γ π) = 1)
  let freeSlot := pairFreeSlot n τ
  let fixedPairVal := pairFixedVal n sbase τ
  let pairOf := pairOfBit n τ
  let bitVal := pairBitVal n sbase τ
  let xOf := pairXOf n sbase τ
  let evalY (y : Fin q → Bool) : Equiv.Perm (Fin n) := cubeEval n ρ γ π (xOf y)
  let a (t : Fin k) : Fin n := ⟨t.1, by omega⟩
  let b (t : Fin k) : Fin n := ⟨k + (ρ ⟨t.1, by omega⟩).1, by have := (ρ ⟨t.1, by omega⟩).2; omega⟩
  let c (t : Fin k) : Fin n := ⟨(π t).1, by have := (π t).2; omega⟩
  let d (t : Fin k) : Fin n := ⟨k + (γ ⟨(π t).1, by have := (π t).2; omega⟩).1, by
    have := (γ ⟨(π t).1, by have := (π t).2; omega⟩).2; omega⟩
  let blkS (t : Fin k) : Finset (Port n) := {some (a t, c t), some (b t, d t)}
  let blkSc (t : Fin k) : Finset (Port n) := {some (a t, d t), some (b t, c t)}
  let forcedOdd : Finset (Port n) :=
    (Finset.univ.filter (fun u : Fin r => k ≤ u.1)).image
      (fun u => some (⟨k + (ρ u).1, by have := (ρ u).2; omega⟩,
                      ⟨k + (γ u).1, by have := (γ u).2; omega⟩))
  let sw0Fn (slot : Fin q) : Finset (Port n) :=
    ((Finset.univ.filter (fun t : Fin k => freeSlot (pairOf ⟨t.1, by omega⟩) = some slot)).biUnion blkS) ∪
    (if freeSlot (pairOf ⟨k, by omega⟩) = some slot then {none} else ∅)
  let sw1Fn (slot : Fin q) : Finset (Port n) :=
    (Finset.univ.filter (fun t : Fin k => freeSlot (pairOf ⟨t.1, by omega⟩) = some slot)).biUnion blkSc
  let fix1Set : Finset (Port n) :=
    forcedOdd ∪
    ((Finset.univ.filter (fun t : Fin k =>
      freeSlot (pairOf ⟨t.1, by omega⟩) = none ∧ fixedPairVal (pairOf ⟨t.1, by omega⟩) = false)).biUnion blkS) ∪
    ((Finset.univ.filter (fun t : Fin k =>
      freeSlot (pairOf ⟨t.1, by omega⟩) = none ∧ fixedPairVal (pairOf ⟨t.1, by omega⟩) = true)).biUnion blkSc) ∪
    (if freeSlot (pairOf ⟨k, by omega⟩) = none ∧ fixedPairVal (pairOf ⟨k, by omega⟩) = false then {none} else ∅)
  let allSw : Finset (Port n) :=
    Finset.univ.biUnion (fun slot : Fin q => sw0Fn slot ∪ sw1Fn slot)
  let fix0Set : Finset (Port n) := (Finset.univ \ fix1Set) \ allSw
  if hval : pairAllValid n sbase τ = true then
    { fix1 := fix1Set
      fix0 := fix0Set
      sw0 := sw0Fn
      sw1 := sw1Fn
      sw0_shore := by
        intro slot z hz
        simp only [sw0Fn, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
          Finset.mem_univ, true_and] at hz
        rcases hz with ⟨t, _, hblk⟩ | htag
        · simp only [blkS, Finset.mem_insert, Finset.mem_singleton] at hblk
          rcases hblk with rfl | rfl
          · simp [isPortS, shoreU, a, c, show t.1 < n / 2 from t.2, show (π t).1 < n / 2 from (π t).2]
          · simp only [isPortS, shoreU, b, d, Finset.mem_filter, Finset.mem_univ, true_and,
              decide_eq_true_eq]
            omega
        · split_ifs at htag with h
          · simp only [Finset.mem_singleton] at htag; rw [htag]; rfl
          · simp at htag
      sw1_shore := by
        intro slot z hz
        simp only [sw1Fn, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hz
        rcases hz with ⟨t, _, hblk⟩
        simp only [blkSc, Finset.mem_insert, Finset.mem_singleton] at hblk
        rcases hblk with rfl | rfl
        · simp only [isPortS, shoreU, a, d, Finset.mem_filter, Finset.mem_univ, true_and,
            decide_eq_false_iff_not]
          have := t.2; omega
        · simp only [isPortS, shoreU, b, c, Finset.mem_filter, Finset.mem_univ, true_and,
            decide_eq_false_iff_not]
          have := (π t).2; omega
      eval := evalY
      eval_spec := by
        have hpair_same : ∀ (y : Fin q → Bool) (idx : Fin m),
            bitVal y (pairU n τ idx) = bitVal y (pairV n τ idx) := by
          intro y idx
          have hu : pairOf (pairU n τ idx) = idx := by
            ext; dsimp only [pairOf, pairOfBit, pairU]; rw [Equiv.symm_apply_apply]; simp
          have hv : pairOf (pairV n τ idx) = idx := by
            ext; dsimp only [pairOf, pairOfBit, pairV]; rw [Equiv.symm_apply_apply]; dsimp only; omega
          simp only [bitVal, pairBitVal, show pairOfBit n τ (pairU n τ idx) = idx from hu,
            show pairOfBit n τ (pairV n τ idx) = idx from hv]
        have hbit_pad : ∀ (y : Fin q → Bool) (i : Fin (2 * m)), k < i.1 →
            bitVal y i = padVal n sbase i.1 := by
          intro y i hi
          let idx := pairOf i
          have hpos : (τ.symm i).1 = 2 * idx.1 ∨ (τ.symm i).1 = 2 * idx.1 + 1 := by
            dsimp only [idx, pairOf, pairOfBit]; omega
          have hnotfree : idx ∉ pairFreeSet n τ := by
            simp only [pairFreeSet, pairIsFree, Finset.mem_filter, Finset.mem_univ, true_and,
              decide_eq_true_eq, not_and]
            intro h1 h2
            rcases hpos with he | ho
            · have : pairU n τ idx = i := by
                dsimp only [pairU]
                have : (⟨2 * idx.1, by omega⟩ : Fin (2 * m)) = τ.symm i := Fin.ext he.symm
                rw [this, Equiv.apply_symm_apply]
              rw [this] at h1; exact absurd h1 (by simp [Fin.le_iff_val_le_val, k]; omega)
            · have : pairV n τ idx = i := by
                dsimp only [pairV]
                have : (⟨2 * idx.1 + 1, by omega⟩ : Fin (2 * m)) = τ.symm i := Fin.ext ho.symm
                rw [this, Equiv.apply_symm_apply]
              rw [this] at h2; exact absurd h2 (by simp [Fin.le_iff_val_le_val, k]; omega)
          have hslot : pairFreeSlot n τ idx = none := by simp [pairFreeSlot, hnotfree]
          simp only [bitVal, pairBitVal, show pairOfBit n τ i = idx from rfl, hslot, pairFixedVal]
          have hvalid := (decide_eq_true_eq.mp hval) idx
          rcases hpos with he | ho
          · have hu : pairU n τ idx = i := by
              dsimp only [pairU]
              have : (⟨2 * idx.1, by omega⟩ : Fin (2 * m)) = τ.symm i := Fin.ext he.symm
              rw [this, Equiv.apply_symm_apply]
            rw [hu, if_pos hi]
          · have hv : pairV n τ idx = i := by
              dsimp only [pairV]
              have : (⟨2 * idx.1 + 1, by omega⟩ : Fin (2 * m)) = τ.symm i := Fin.ext ho.symm
              rw [this, Equiv.apply_symm_apply]
            rw [hv]
            by_cases hu : n / 2 < (pairU n τ idx).1
            · rw [if_pos hu]
              simp only [pairValid, hv, hu, show n / 2 < i.1 from hi, and_self, ↓reduceIte,
                decide_eq_true_eq] at hvalid
              exact hvalid
            · rw [if_neg hu]
        have hsign_y : ∀ y : Fin q → Bool,
            (Equiv.Perm.sign (evalY y) = -1) ↔ (bitVal y ⟨k, by omega⟩ = false) := by
          intro y
          have hsum_all : (∑ i : Fin (2 * m), if bitVal y i then (1 : ZMod 2) else 0) = 0 := by
            have hperm := Equiv.sum_comp τ (fun i : Fin (2 * m) => if bitVal y i then (1 : ZMod 2) else 0)
            rw [← hperm]
            have hsplit : (∑ j : Fin (2 * m), if bitVal y (τ j) then (1 : ZMod 2) else 0) =
                ∑ idx : Fin m, ((if bitVal y (pairU n τ idx) then (1 : ZMod 2) else 0) +
                  (if bitVal y (pairV n τ idx) then (1 : ZMod 2) else 0)) := by
              let ev : Fin m → Fin (2 * m) := fun idx => ⟨2 * idx.1, by omega⟩
              let od : Fin m → Fin (2 * m) := fun idx => ⟨2 * idx.1 + 1, by omega⟩
              have huniv : (Finset.univ : Finset (Fin (2 * m))) =
                  Finset.univ.image ev ∪ Finset.univ.image od := by
                ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_and, true_iff]
                by_cases he : j.1 % 2 = 0
                · left; exact ⟨⟨j.1 / 2, by omega⟩, by ext; dsimp only [ev]; omega⟩
                · right; exact ⟨⟨j.1 / 2, by omega⟩, by ext; dsimp only [od]; omega⟩
              have hdisj : Disjoint (Finset.univ.image ev) (Finset.univ.image od) := by
                rw [Finset.disjoint_left]; intro j h1 h2
                obtain ⟨i1, _, rfl⟩ := Finset.mem_image.mp h1
                obtain ⟨i2, _, hEq⟩ := Finset.mem_image.mp h2
                have := congrArg Fin.val hEq; dsimp only [ev, od] at this; omega
              rw [huniv, Finset.sum_union hdisj,
                  Finset.sum_image (fun i1 _ i2 _ h => by have := congrArg Fin.val h; ext; dsimp only [ev] at this; omega),
                  Finset.sum_image (fun i1 _ i2 _ h => by have := congrArg Fin.val h; ext; dsimp only [od] at this; omega),
                  ← Finset.sum_add_distrib]
              rfl
            rw [hsplit]
            apply Finset.sum_eq_zero
            intro idx _
            rw [hpair_same y idx]
            cases bitVal y (pairV n τ idx) <;> decide
          let S_sw : Finset (Fin (2 * m)) := Finset.univ.filter (fun i => i.1 < k)
          let S_pad : Finset (Fin (2 * m)) := Finset.univ.filter (fun i => k < i.1)
          have huniv3 : (Finset.univ : Finset (Fin (2 * m))) =
              insert ⟨k, by omega⟩ (S_sw ∪ S_pad) := by
            ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, S_sw, S_pad,
              Finset.mem_filter, true_and, true_iff]
            by_cases h1 : i.1 < k
            · right; left; exact h1
            · by_cases h2 : k < i.1
              · right; right; exact h2
              · left; ext; dsimp only; omega
          have hdisj_sp : Disjoint S_sw S_pad := by
            rw [Finset.disjoint_left]; intro i h1 h2
            simp only [S_sw, S_pad, Finset.mem_filter] at h1 h2; omega
          have hnot_k : (⟨k, by omega⟩ : Fin (2 * m)) ∉ S_sw ∪ S_pad := by
            simp [S_sw, S_pad]
          rw [huniv3, Finset.sum_insert hnot_k, Finset.sum_union hdisj_sp] at hsum_all
          have hsum_pad : (∑ i ∈ S_pad, if bitVal y i then (1 : ZMod 2) else 0) =
              if sbase then 1 else 0 := by
            have hcongr : ∀ i ∈ S_pad, (if bitVal y i then (1 : ZMod 2) else 0) =
                if i.1 = k + 1 then (if sbase then 1 else 0) else 0 := by
              intro i hi
              have hgt : k < i.1 := (Finset.mem_filter.mp hi).2
              rw [hbit_pad y i hgt]
              dsimp only [padVal, k]
              by_cases hi1 : i.1 = n / 2 + 1 <;> by_cases hs : sbase = true <;> simp [hi1, hs]
            rw [Finset.sum_congr rfl hcongr]
            have hk1_mem : (⟨k + 1, by omega⟩ : Fin (2 * m)) ∈ S_pad := by simp [S_pad]
            rw [Finset.sum_eq_single ⟨k + 1, by omega⟩]
            · simp
            · intro i _ hne
              have : i.1 ≠ k + 1 := fun h => hne (Fin.ext h)
              simp [this]
            · intro h; exact (h hk1_mem).elim
          have hsum_sw : (∑ i ∈ S_sw, if bitVal y i then (1 : ZMod 2) else 0) =
              ((Finset.univ.filter (fun t : Fin k => xOf y t = true)).card : ZMod 2) := by
            rw [Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro i1 _ i2 _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
            · intro t _; exact ⟨⟨t.1, by omega⟩, by simp [S_sw, t.2], by ext; rfl⟩
            · intro i hi; simp [xOf, pairXOf, bitVal]
          rw [hsum_pad, hsum_sw] at hsum_all
          have hsign_eval := (cubeEval_apply_and_sign n ρ γ π (xOf y)).2.2
          let cnt := (Finset.univ.filter (fun t : Fin k => xOf y t = true)).card
          have hcnt_parity : ((-1 : ℤˣ) ^ cnt = 1 ↔ (cnt : ZMod 2) = 0) ∧
              ((-1 : ℤˣ) ^ cnt = -1 ↔ (cnt : ZMod 2) = 1) := by
            have hmod : cnt % 2 = 0 ∨ cnt % 2 = 1 := Nat.mod_two_eq_zero_or_one cnt
            rcases hmod with he | ho
            · have hpow : (-1 : ℤˣ) ^ cnt = 1 := by
                rw [← Nat.div_add_mod cnt 2, he, add_zero, pow_mul]; simp
              have hz : (cnt : ZMod 2) = 0 := by
                rw [ZMod.natCast_eq_zero_iff]; exact Nat.dvd_of_mod_eq_zero he
              rw [hpow, hz]; constructor <;> decide
            · have hpow : (-1 : ℤˣ) ^ cnt = -1 := by
                rw [← Nat.div_add_mod cnt 2, ho, pow_add, pow_mul]; simp
              have hz : (cnt : ZMod 2) = 1 := by
                rw [← Nat.div_add_mod cnt 2, ho]; push_cast
                have : (2 : ZMod 2) = 0 := rfl
                simp [this]
              rw [hpow, hz]; constructor <;> decide
          have h01 : (cnt : ZMod 2) = 0 ∨ (cnt : ZMod 2) = 1 := by
            rcases Nat.mod_two_eq_zero_or_one cnt with h | h
            · left; rw [ZMod.natCast_eq_zero_iff]; exact Nat.dvd_of_mod_eq_zero h
            · right; rw [← Nat.div_add_mod cnt 2, h]; push_cast
              have : (2 : ZMod 2) = 0 := rfl; simp [this]
          change Equiv.Perm.sign (evalY y) = -1 ↔ _
          rw [hsign_eval]
          rcases Int.units_eq_one_or (Equiv.Perm.sign (cubeBase n ρ γ π)) with hsb | hsb
          · have hsbt : sbase = true := by simp [sbase, hsb]
            rw [hsb, one_mul]
            rw [hsbt, if_pos rfl] at hsum_all
            rw [hcnt_parity.2]
            cases htag : bitVal y ⟨k, by omega⟩ <;> simp only [htag, Bool.false_eq_true, ↓reduceIte] at hsum_all ⊢
            · rcases h01 with hc | hc <;> rw [hc] at hsum_all ⊢
              · exfalso; exact absurd hsum_all (by decide)
              · simp
            · rcases h01 with hc | hc <;> rw [hc] at hsum_all ⊢
              · simp
              · exfalso; exact absurd hsum_all (by decide)
          · have hsbf : sbase = false := by simp [sbase, hsb]
            rw [hsb]
            rw [hsbf] at hsum_all
            simp only [Bool.false_eq_true, ↓reduceIte] at hsum_all
            have hneg1 : (-1 : ℤˣ) * (-1 : ℤˣ) ^ cnt = -1 ↔ (-1 : ℤˣ) ^ cnt = 1 := by
              rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ cnt) with h | h <;> rw [h] <;> decide
            rw [hneg1, hcnt_parity.1]
            cases htag : bitVal y ⟨k, by omega⟩ <;> simp only [htag, Bool.false_eq_true, ↓reduceIte] at hsum_all ⊢
            · rcases h01 with hc | hc <;> rw [hc] at hsum_all ⊢
              · simp
              · exfalso; exact absurd hsum_all (by decide)
            · rcases h01 with hc | hc <;> rw [hc] at hsum_all ⊢
              · exfalso; exact absurd hsum_all (by decide)
              · simp
        intro y z
        have hmem : z ∈ permPortSet (evalY y) ↔
            z ∈ fix1Set ∨ ∃ slot : Fin q, (y slot = false ∧ z ∈ sw0Fn slot) ∨ (y slot = true ∧ z ∈ sw1Fn slot) := by
          cases z with
          | none =>
            rw [mem_permPortSet_none, hsign_y y]
            simp only [bitVal, pairBitVal, fix1Set, sw0Fn, sw1Fn, forcedOdd, blkS, blkSc,
              Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
              Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, and_false, exists_false,
              false_or, or_false]
            cases hslot : freeSlot (pairOf ⟨k, by omega⟩) with
            | none =>
              cases hfv : fixedPairVal (pairOf ⟨k, by omega⟩) <;> simp [freeSlot, fixedPairVal, pairOf, hslot, hfv]
            | some s0 =>
              simp only [freeSlot, fixedPairVal, pairOf] at hslot ⊢
              simp only [hslot, reduceCtorEq, false_and, ↓reduceIte, Finset.notMem_empty, false_or]
              constructor
              · intro h; exact ⟨s0, by simp [h]⟩
              · rintro ⟨slot, hys, hmem_s⟩
                split_ifs at hmem_s with heq
                · have : s0 = slot := Option.some.inj heq
                  subst this; exact hys
                · simp at hmem_s
          | some ij =>
            rcases ij with ⟨i, j⟩
            rw [mem_permPortSet_some]
            obtain ⟨hab, hu_fix, _⟩ := cubeEval_apply_and_sign n ρ γ π (xOf y)
            dsimp only at hab hu_fix

            have hnone_ne : ∀ (P : Prop) [Decidable P], (some (i, j) ∈ (if P then ({none} : Finset (Port n)) else ∅)) ↔ False := by
              intro P _; split_ifs <;> simp
            by_cases hi : i.1 < k
            · let t0 : Fin k := ⟨i.1, hi⟩
              have ha0 : a t0 = i := by ext; rfl
              have hval_i : evalY y i = if bitVal y ⟨t0.1, by omega⟩ then d t0 else c t0 := by
                have h1 := (hab t0).1
                have ha0' : (⟨t0.1, by omega⟩ : Fin n) = i := ha0
                rw [ha0'] at h1
                exact h1
              have hnot_odd : some (i, j) ∉ forcedOdd := by
                simp only [forcedOdd, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
                  Option.some.injEq, Prod.mk.injEq, not_exists, not_and]
                intro u _ h1 _; have := congrArg Fin.val h1; dsimp only at this; omega
              have hblkS_iff : ∀ t : Fin k, some (i, j) ∈ blkS t ↔ t = t0 ∧ j = c t0 := by
                intro t
                simp only [blkS, Finset.mem_insert, Finset.mem_singleton, Option.some.injEq, Prod.mk.injEq]
                constructor
                · rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
                  · have ht : t = t0 := Fin.ext (by simpa [a] using (congrArg Fin.val h1).symm)
                    subst ht; exact ⟨rfl, h2⟩
                  · exfalso; have := congrArg Fin.val h1; dsimp only [b] at this; omega
                · rintro ⟨rfl, rfl⟩; left; exact ⟨ha0.symm, rfl⟩
              have hblkSc_iff : ∀ t : Fin k, some (i, j) ∈ blkSc t ↔ t = t0 ∧ j = d t0 := by
                intro t
                simp only [blkSc, Finset.mem_insert, Finset.mem_singleton, Option.some.injEq, Prod.mk.injEq]
                constructor
                · rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
                  · have ht : t = t0 := Fin.ext (by simpa [a] using (congrArg Fin.val h1).symm)
                    subst ht; exact ⟨rfl, h2⟩
                  · exfalso; have := congrArg Fin.val h1; dsimp only [b] at this; omega
                · rintro ⟨rfl, rfl⟩; left; exact ⟨ha0.symm, rfl⟩
              rw [hval_i]
              simp only [fix1Set, sw0Fn, sw1Fn, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
                Finset.mem_univ, true_and, hnot_odd, false_or, hnone_ne, or_false, hblkS_iff, hblkSc_iff,
                ← and_assoc, exists_and_right, exists_eq_right]
              have hcd_ne : c t0 ≠ d t0 := fun h => by
                have := congrArg Fin.val h; dsimp only [c, d] at this; have := (π t0).2; omega
              cases hslot : freeSlot (pairOf ⟨t0.1, by omega⟩) with
              | none =>
                simp only [bitVal, pairBitVal, freeSlot, pairOf] at hslot ⊢
                simp only [hslot, reduceCtorEq, and_false, false_and, or_self, exists_false, or_false,
                  false_or, true_and]
                cases hfv : fixedPairVal (pairOf ⟨t0.1, by omega⟩) <;>
                  simp only [fixedPairVal, pairOf] at hfv ⊢ <;>
                  simp only [hfv, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, false_and,
                    true_and, or_false, false_or] <;>
                  exact eq_comm
              | some s0 =>
                simp only [bitVal, pairBitVal, freeSlot, pairOf] at hslot ⊢
                simp only [hslot, reduceCtorEq, false_and, false_or, or_false]
                cases hys : y s0 <;> simp only [hys, Bool.false_eq_true, ↓reduceIte]
                · constructor
                  · intro hj; exact ⟨s0, Or.inl ⟨⟨hys, rfl⟩, hj.symm⟩⟩
                  · rintro ⟨slot, ⟨⟨h1, h2⟩, hj⟩ | ⟨⟨h1, h2⟩, _⟩⟩
                    · exact hj.symm
                    · have : s0 = slot := Option.some.inj h2; subst this; rw [hys] at h1; cases h1
                · constructor
                  · intro hj; exact ⟨s0, Or.inr ⟨⟨hys, rfl⟩, hj.symm⟩⟩
                  · rintro ⟨slot, ⟨⟨h1, h2⟩, _⟩ | ⟨⟨h1, h2⟩, hj⟩⟩
                    · have : s0 = slot := Option.some.inj h2; subst this; rw [hys] at h1; cases h1
                    · exact hj.symm
            · let v : Fin r := ⟨i.1 - k, by omega⟩
              let u := ρ.symm v
              have hru : k + (ρ u).1 = i.1 := by rw [Equiv.apply_symm_apply]; dsimp only [v]; omega
              have hi_eq : (⟨k + (ρ u).1, by have := (ρ u).2; omega⟩ : Fin n) = i := Fin.ext hru
              by_cases hu : u.1 < k
              · let t0 : Fin k := ⟨u.1, hu⟩
                have hb0 : b t0 = i := by
                  have htu : (⟨t0.1, by omega⟩ : Fin r) = u := by ext; rfl
                  simpa [b, htu] using hi_eq
                have hval_i : evalY y i = if bitVal y ⟨t0.1, by omega⟩ then c t0 else d t0 := by
                  have h1 := (hab t0).2
                  have hb0' : (⟨n / 2 + (ρ ⟨t0.1, by omega⟩).1, by have := (ρ ⟨t0.1, by omega⟩).2; omega⟩ : Fin n) = i := hb0
                  rw [hb0'] at h1
                  exact h1
                have hnot_odd : some (i, j) ∉ forcedOdd := by
                  simp only [forcedOdd, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
                    Option.some.injEq, Prod.mk.injEq, not_exists, not_and]
                  intro u' hu' h1 _
                  have hρeq : ρ u' = ρ u := Fin.ext (by have := congrArg Fin.val h1; dsimp only at this; omega)
                  have := congrArg Fin.val (ρ.injective hρeq); omega
                have hblkS_iff : ∀ t : Fin k, some (i, j) ∈ blkS t ↔ t = t0 ∧ j = d t0 := by
                  intro t
                  simp only [blkS, Finset.mem_insert, Finset.mem_singleton, Option.some.injEq, Prod.mk.injEq]
                  constructor
                  · rintro (⟨h1, _⟩ | ⟨h1, h2⟩)
                    · exfalso; have := congrArg Fin.val h1; dsimp only [a] at this; omega
                    · have hρeq : ρ ⟨t.1, by omega⟩ = ρ u := Fin.ext (by have := congrArg Fin.val h1; dsimp only [b] at this; omega)
                      have ht : t = t0 := Fin.ext (by simpa [t0] using congrArg Fin.val (ρ.injective hρeq))
                      subst ht; exact ⟨rfl, h2⟩
                  · rintro ⟨rfl, rfl⟩; right; exact ⟨hb0.symm, rfl⟩
                have hblkSc_iff : ∀ t : Fin k, some (i, j) ∈ blkSc t ↔ t = t0 ∧ j = c t0 := by
                  intro t
                  simp only [blkSc, Finset.mem_insert, Finset.mem_singleton, Option.some.injEq, Prod.mk.injEq]
                  constructor
                  · rintro (⟨h1, _⟩ | ⟨h1, h2⟩)
                    · exfalso; have := congrArg Fin.val h1; dsimp only [a] at this; omega
                    · have hρeq : ρ ⟨t.1, by omega⟩ = ρ u := Fin.ext (by have := congrArg Fin.val h1; dsimp only [b] at this; omega)
                      have ht : t = t0 := Fin.ext (by simpa [t0] using congrArg Fin.val (ρ.injective hρeq))
                      subst ht; exact ⟨rfl, h2⟩
                  · rintro ⟨rfl, rfl⟩; right; exact ⟨hb0.symm, rfl⟩
                rw [hval_i]
                simp only [fix1Set, sw0Fn, sw1Fn, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
                  Finset.mem_univ, true_and, hnot_odd, false_or, hnone_ne, or_false, hblkS_iff, hblkSc_iff,
                  ← and_assoc, exists_and_right, exists_eq_right]
                cases hslot : freeSlot (pairOf ⟨t0.1, by omega⟩) with
                | none =>
                  simp only [bitVal, pairBitVal, freeSlot, pairOf] at hslot ⊢
                  simp only [hslot, reduceCtorEq, and_false, false_and, or_self, exists_false, or_false,
                    false_or, true_and]
                  cases hfv : fixedPairVal (pairOf ⟨t0.1, by omega⟩) <;>
                    simp only [fixedPairVal, pairOf] at hfv ⊢ <;>
                    simp only [hfv, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, false_and,
                      true_and, or_false, false_or] <;>
                    exact eq_comm
                | some s0 =>
                  simp only [bitVal, pairBitVal, freeSlot, pairOf] at hslot ⊢
                  simp only [hslot, reduceCtorEq, false_and, false_or, or_false]
                  cases hys : y s0 <;> simp only [hys, Bool.false_eq_true, ↓reduceIte]
                  · constructor
                    · intro hj; exact ⟨s0, Or.inl ⟨⟨hys, rfl⟩, hj.symm⟩⟩
                    · rintro ⟨slot, ⟨⟨h1, h2⟩, hj⟩ | ⟨⟨h1, h2⟩, _⟩⟩
                      · exact hj.symm
                      · have : s0 = slot := Option.some.inj h2; subst this; rw [hys] at h1; cases h1
                  · constructor
                    · intro hj; exact ⟨s0, Or.inr ⟨⟨hys, rfl⟩, hj.symm⟩⟩
                    · rintro ⟨slot, ⟨⟨h1, h2⟩, _⟩ | ⟨⟨h1, h2⟩, hj⟩⟩
                      · have : s0 = slot := Option.some.inj h2; subst this; rw [hys] at h1; cases h1
                      · exact hj.symm
              · have hval_i : evalY y i = ⟨k + (γ u).1, by have := (γ u).2; omega⟩ := by
                  have h1 := hu_fix u (by omega)
                  have hi' : (⟨n / 2 + (ρ u).1, by have := (ρ u).2; omega⟩ : Fin n) = i := hi_eq
                  rw [hi'] at h1
                  exact h1
                have hnot_blkS : ∀ t : Fin k, some (i, j) ∉ blkS t := fun t ht => by
                  simp only [blkS, Finset.mem_insert, Finset.mem_singleton, Option.some.injEq, Prod.mk.injEq] at ht
                  rcases ht with ⟨h1, _⟩ | ⟨h1, _⟩
                  · have := congrArg Fin.val h1; dsimp only [a] at this; omega
                  · have hρeq : ρ ⟨t.1, by omega⟩ = ρ u := Fin.ext (by have := congrArg Fin.val h1; dsimp only [b] at this; omega)
                    have := congrArg Fin.val (ρ.injective hρeq); dsimp only at this; omega
                have hnot_blkSc : ∀ t : Fin k, some (i, j) ∉ blkSc t := fun t ht => by
                  simp only [blkSc, Finset.mem_insert, Finset.mem_singleton, Option.some.injEq, Prod.mk.injEq] at ht
                  rcases ht with ⟨h1, _⟩ | ⟨h1, _⟩
                  · have := congrArg Fin.val h1; dsimp only [a] at this; omega
                  · have hρeq : ρ ⟨t.1, by omega⟩ = ρ u := Fin.ext (by have := congrArg Fin.val h1; dsimp only [b] at this; omega)
                    have := congrArg Fin.val (ρ.injective hρeq); dsimp only at this; omega
                have hodd_iff : some (i, j) ∈ forcedOdd ↔ j = ⟨k + (γ u).1, by have := (γ u).2; omega⟩ := by
                  simp only [forcedOdd, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
                    Option.some.injEq, Prod.mk.injEq]
                  constructor
                  · rintro ⟨u', _, h1, h2⟩
                    have hρeq : ρ u' = ρ u := Fin.ext (by have := congrArg Fin.val h1; dsimp only at this; omega)
                    have hu' : u' = u := ρ.injective hρeq
                    subst hu'; exact h2.symm
                  · intro hj; exact ⟨u, by omega, hi_eq, hj.symm⟩
                rw [hval_i]
                simp only [fix1Set, sw0Fn, sw1Fn, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
                  Finset.mem_univ, true_and, hodd_iff, hnot_blkS, hnot_blkSc, hnone_ne,
                  and_false, or_self, exists_false, or_false, false_or]
                exact eq_comm

        have hdisj_all :
            (∀ slot : Fin q, Disjoint fix1Set (sw0Fn slot)) ∧
            (∀ slot : Fin q, Disjoint fix1Set (sw1Fn slot)) ∧
            (∀ s1 s2 : Fin q, Disjoint (sw0Fn s1) (sw1Fn s2)) ∧
            (∀ s1 s2 : Fin q, s1 ≠ s2 → Disjoint (sw0Fn s1) (sw0Fn s2)) ∧
            (∀ s1 s2 : Fin q, s1 ≠ s2 → Disjoint (sw1Fn s1) (sw1Fn s2)) := by
          have hsw_sh : ∀ s1 s2 : Fin q, Disjoint (sw0Fn s1) (sw1Fn s2) := by
            intro s1 s2; rw [Finset.disjoint_left]; intro z' h1 h2
            have hS1 : isPortS n z' = true := by
              simp only [sw0Fn, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
                Finset.mem_univ, true_and] at h1
              rcases h1 with ⟨t, _, hblk⟩ | htag
              · simp only [blkS, Finset.mem_insert, Finset.mem_singleton] at hblk
                rcases hblk with rfl | rfl
                · simp [isPortS, shoreU, a, c, show t.1 < n / 2 from t.2, show (π t).1 < n / 2 from (π t).2]
                · simp only [isPortS, shoreU, b, d, Finset.mem_filter, Finset.mem_univ, true_and,
                    decide_eq_true_eq]; omega
              · split_ifs at htag with h
                · simp only [Finset.mem_singleton] at htag; rw [htag]; rfl
                · simp at htag
            have hS2 : isPortS n z' = false := by
              simp only [sw1Fn, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at h2
              rcases h2 with ⟨t, _, hblk⟩
              simp only [blkSc, Finset.mem_insert, Finset.mem_singleton] at hblk
              rcases hblk with rfl | rfl
              · simp only [isPortS, shoreU, a, d, Finset.mem_filter, Finset.mem_univ, true_and,
                  decide_eq_false_iff_not]; have := t.2; omega
              · simp only [isPortS, shoreU, b, c, Finset.mem_filter, Finset.mem_univ, true_and,
                  decide_eq_false_iff_not]; have := (π t).2; omega
            rw [hS1] at hS2; cases hS2
          have hblkS_disj : ∀ t1 t2 : Fin k, t1 ≠ t2 → Disjoint (blkS t1) (blkS t2) := by
            intro t1 t2 hne; rw [Finset.disjoint_left]; intro z' h1 h2
            simp only [blkS, Finset.mem_insert, Finset.mem_singleton] at h1 h2
            rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2
            · simp only [Option.some.injEq, Prod.mk.injEq] at h2
              exact hne (Fin.ext (by simpa [a] using congrArg Fin.val h2.1))
            · simp only [Option.some.injEq, Prod.mk.injEq] at h2
              have := congrArg Fin.val h2.1; dsimp only [a, b] at this; omega
            · simp only [Option.some.injEq, Prod.mk.injEq] at h2
              have := congrArg Fin.val h2.1; dsimp only [a, b] at this; omega
            · simp only [Option.some.injEq, Prod.mk.injEq] at h2
              have hv : (ρ ⟨t1.1, by omega⟩).1 = (ρ ⟨t2.1, by omega⟩).1 := by
                have := congrArg Fin.val h2.1; dsimp only [b] at this; omega
              have hρ := ρ.injective (Fin.ext hv)
              exact hne (Fin.ext (by simpa using congrArg Fin.val hρ))
          have hblkSc_disj : ∀ t1 t2 : Fin k, t1 ≠ t2 → Disjoint (blkSc t1) (blkSc t2) := by
            intro t1 t2 hne; rw [Finset.disjoint_left]; intro z' h1 h2
            simp only [blkSc, Finset.mem_insert, Finset.mem_singleton] at h1 h2
            rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2
            · simp only [Option.some.injEq, Prod.mk.injEq] at h2
              exact hne (Fin.ext (by simpa [a] using congrArg Fin.val h2.1))
            · simp only [Option.some.injEq, Prod.mk.injEq] at h2
              have := congrArg Fin.val h2.1; dsimp only [a, b] at this; omega
            · simp only [Option.some.injEq, Prod.mk.injEq] at h2
              have := congrArg Fin.val h2.1; dsimp only [a, b] at this; omega
            · simp only [Option.some.injEq, Prod.mk.injEq] at h2
              have hv : (ρ ⟨t1.1, by omega⟩).1 = (ρ ⟨t2.1, by omega⟩).1 := by
                have := congrArg Fin.val h2.1; dsimp only [b] at this; omega
              have hρ := ρ.injective (Fin.ext hv)
              exact hne (Fin.ext (by simpa using congrArg Fin.val hρ))
          have hblk_odd_disj : ∀ t : Fin k, Disjoint forcedOdd (blkS t) ∧ Disjoint forcedOdd (blkSc t) := by
            intro t
            constructor <;> rw [Finset.disjoint_left] <;> intro z' h1 h2
            · simp only [forcedOdd, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at h1
              rcases h1 with ⟨u, hu, rfl⟩
              simp only [blkS, Finset.mem_insert, Finset.mem_singleton, Option.some.injEq, Prod.mk.injEq] at h2
              rcases h2 with ⟨h2, _⟩ | ⟨h2, _⟩
              · have := congrArg Fin.val h2; dsimp only [a] at this; omega
              · have hv : (ρ u).1 = (ρ ⟨t.1, by omega⟩).1 := by
                  have := congrArg Fin.val h2; dsimp only [b] at this; omega
                have hρ := congrArg Fin.val (ρ.injective (Fin.ext hv))
                dsimp only at hρ
                have ht : t.1 < k := t.2; omega
            · simp only [forcedOdd, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at h1
              rcases h1 with ⟨u, hu, rfl⟩
              simp only [blkSc, Finset.mem_insert, Finset.mem_singleton, Option.some.injEq, Prod.mk.injEq] at h2
              rcases h2 with ⟨h2, _⟩ | ⟨h2, _⟩
              · have := congrArg Fin.val h2; dsimp only [a] at this; omega
              · have hv : (ρ u).1 = (ρ ⟨t.1, by omega⟩).1 := by
                  have := congrArg Fin.val h2; dsimp only [b] at this; omega
                have hρ := congrArg Fin.val (ρ.injective (Fin.ext hv))
                dsimp only at hρ
                have ht : t.1 < k := t.2; omega
          have hblk_SSc_disj : ∀ t1 t2 : Fin k, Disjoint (blkS t1) (blkSc t2) := by
            intro t1 t2; rw [Finset.disjoint_left]; intro z' h1 h2
            simp only [blkS, blkSc, Finset.mem_insert, Finset.mem_singleton] at h1 h2
            rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2 <;>
              simp only [Option.some.injEq, Prod.mk.injEq] at h2
            · have := congrArg Fin.val h2.2; dsimp only [c, d] at this; have := (π t1).2; omega
            · have := congrArg Fin.val h2.1; dsimp only [a, b] at this; omega
            · have := congrArg Fin.val h2.1; dsimp only [a, b] at this; omega
            · have := congrArg Fin.val h2.2; dsimp only [c, d] at this; have := (π t2).2; omega
          refine ⟨?_, ?_, hsw_sh, ?_, ?_⟩
          · intro slot; rw [Finset.disjoint_left]; intro z' h1 h2
            simp only [fix1Set, sw0Fn, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
              Finset.mem_univ, true_and] at h1 h2
            rcases h2 with ⟨t2, ht2, hz2⟩ | htag2
            · rcases h1 with ((hodd | ⟨t1, ht1, hz1⟩) | ⟨t1, _, hz1⟩) | htag1
              · exact Finset.disjoint_left.mp (hblk_odd_disj t2).1 hodd hz2
              · by_cases heq : t1 = t2
                · subst heq; rw [ht1.1] at ht2; cases ht2
                · exact Finset.disjoint_left.mp (hblkS_disj t1 t2 heq) hz1 hz2
              · exact Finset.disjoint_left.mp (hblk_SSc_disj t2 t1) hz2 hz1
              · split_ifs at htag1
                · simp only [Finset.mem_singleton] at htag1; subst htag1; simp [blkS] at hz2
                · simp at htag1
            · split_ifs at htag2 with h2t
              · simp only [Finset.mem_singleton] at htag2; subst htag2
                rcases h1 with ((hodd | ⟨_, _, hz1⟩) | ⟨_, _, hz1⟩) | htag1
                · simp [forcedOdd] at hodd
                · simp [blkS] at hz1
                · simp [blkSc] at hz1
                · split_ifs at htag1 with h1t
                  · rw [h1t.1] at h2t; cases h2t
                  · simp at htag1
              · simp at htag2
          · intro slot; rw [Finset.disjoint_left]; intro z' h1 h2
            simp only [fix1Set, sw1Fn, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
              Finset.mem_univ, true_and] at h1 h2
            rcases h2 with ⟨t2, ht2, hz2⟩
            rcases h1 with ((hodd | ⟨t1, _, hz1⟩) | ⟨t1, ht1, hz1⟩) | htag1
            · exact Finset.disjoint_left.mp (hblk_odd_disj t2).2 hodd hz2
            · exact Finset.disjoint_left.mp (hblk_SSc_disj t1 t2) hz1 hz2
            · by_cases heq : t1 = t2
              · subst heq; rw [ht1.1] at ht2; cases ht2
              · exact Finset.disjoint_left.mp (hblkSc_disj t1 t2 heq) hz1 hz2
            · split_ifs at htag1
              · simp only [Finset.mem_singleton] at htag1; subst htag1; simp [blkSc] at hz2
              · simp at htag1
          · intro s1 s2 hne; rw [Finset.disjoint_left]; intro z' h1 h2
            simp only [sw0Fn, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
              Finset.mem_univ, true_and] at h1 h2
            rcases h1 with ⟨t1, ht1, hz1⟩ | htag1 <;> rcases h2 with ⟨t2, ht2, hz2⟩ | htag2
            · by_cases heq : t1 = t2
              · subst heq; rw [ht1] at ht2; exact hne (Option.some.inj ht2)
              · exact Finset.disjoint_left.mp (hblkS_disj t1 t2 heq) hz1 hz2
            · split_ifs at htag2; · simp at htag2; subst htag2; simp [blkS] at hz1
              · simp at htag2
            · split_ifs at htag1; · simp at htag1; subst htag1; simp [blkS] at hz2
              · simp at htag1
            · split_ifs at htag1 with h1t <;> split_ifs at htag2 with h2t
              · rw [h1t] at h2t; exact hne (Option.some.inj h2t)
              · simp at htag2
              · simp at htag1
              · simp at htag1
          · intro s1 s2 hne; rw [Finset.disjoint_left]; intro z' h1 h2
            simp only [sw1Fn, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
            rcases h1 with ⟨t1, ht1, hz1⟩; rcases h2 with ⟨t2, ht2, hz2⟩
            by_cases heq : t1 = t2
            · subst heq; rw [ht1] at ht2; exact hne (Option.some.inj ht2)
            · exact Finset.disjoint_left.mp (hblkSc_disj t1 t2 heq) hz1 hz2
        refine ⟨hmem, ?_⟩
        rw [hmem]
        simp only [fix0Set, allSw, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_union, not_or, not_exists]
        constructor
        · rintro ⟨hnot1, hnotSw⟩
          by_cases hA : ∃ slot : Fin q, z ∈ sw0Fn slot ∨ z ∈ sw1Fn slot
          · right
            rcases hA with ⟨slot, h0 | h1⟩
            · refine ⟨slot, Or.inl ⟨?_, h0⟩⟩
              cases hy : y slot
              · exact (hnotSw slot).1 ⟨hy, h0⟩ |> False.elim
              · rfl
            · refine ⟨slot, Or.inr ⟨?_, h1⟩⟩
              cases hy : y slot
              · rfl
              · exact (hnotSw slot).2 ⟨hy, h1⟩ |> False.elim
          · left; exact ⟨hnot1, fun slot => by push Not at hA; exact hA slot⟩
        · rintro (⟨hnot1, hnotA⟩ | ⟨slot, ⟨hy, hz0⟩ | ⟨hy, hz1⟩⟩)
          · refine ⟨hnot1, fun slot => ⟨?_, ?_⟩⟩
            · rintro ⟨_, hz0⟩; exact (hnotA slot).1 hz0
            · rintro ⟨_, hz1⟩; exact (hnotA slot).2 hz1
          · refine ⟨fun h1 => Finset.disjoint_left.mp (hdisj_all.1 slot) h1 hz0, fun slot' => ⟨?_, ?_⟩⟩
            · rintro ⟨hy', hz0'⟩
              by_cases heq : slot = slot'
              · subst heq; rw [hy] at hy'; cases hy'
              · exact Finset.disjoint_left.mp (hdisj_all.2.2.2.1 slot slot' heq) hz0 hz0'
            · rintro ⟨_, hz1'⟩
              exact Finset.disjoint_left.mp (hdisj_all.2.2.1 slot slot') hz0 hz1'
          · refine ⟨fun h1 => Finset.disjoint_left.mp (hdisj_all.2.1 slot) h1 hz1, fun slot' => ⟨?_, ?_⟩⟩
            · rintro ⟨_, hz0'⟩
              exact Finset.disjoint_left.mp (hdisj_all.2.2.1 slot' slot) hz0' hz1
            · rintro ⟨hy', hz1'⟩
              by_cases heq : slot = slot'
              · subst heq; rw [hy] at hy'; cases hy'
              · exact Finset.disjoint_left.mp (hdisj_all.2.2.2.2 slot slot' heq) hz1 hz1' }
  else
    { fix1 := permPortSet (cubeBase n ρ γ π)
      fix0 := Finset.univ \ permPortSet (cubeBase n ρ γ π)
      sw0 := fun _ => ∅
      sw1 := fun _ => ∅
      sw0_shore := fun _ _ h => by simp at h
      sw1_shore := fun _ _ h => by simp at h
      eval := fun _ => cubeBase n ρ γ π
      eval_spec := fun _ z => by simp }

private lemma pieceOfCubePair_eval (n : ℕ) (ρ γ : Equiv.Perm (Fin (n - n / 2)))
    (π : Equiv.Perm (Fin (n / 2))) (τ : Equiv.Perm (Fin (2 * ((n + 2) / 4 + 1))))
    (hval : pairAllValid n (decide (Equiv.Perm.sign (cubeBase n ρ γ π) = 1)) τ = true)
    (y : Fin ((n + 2) / 4) → Bool) :
    (pieceOfCubePair n ρ γ π τ).eval y =
      cubeEval n ρ γ π (pairXOf n (decide (Equiv.Perm.sign (cubeBase n ρ γ π) = 1)) τ y) := by
  simp [pieceOfCubePair, hval]

private lemma mem_pieceOfCubePair (n : ℕ) (ρ γ : Equiv.Perm (Fin (n - n / 2)))
    (π : Equiv.Perm (Fin (n / 2))) (x : Fin (n / 2) → Bool)
    (τ : Equiv.Perm (Fin (2 * ((n + 2) / 4 + 1)))) :
    let k := n / 2
    let q := (n + 2) / 4
    let m := q + 1
    let σ := cubeEval n ρ γ π x
    let sbase : Bool := decide (Equiv.Perm.sign (cubeBase n ρ γ π) = 1)
    let v : Fin (2 * m) → Bool := fun i =>
      if h1 : i.1 < k then x ⟨i.1, h1⟩
      else if i.1 = k then decide (Equiv.Perm.sign σ = 1)
      else padVal n sbase i.1
    (∀ idx : Fin m, v (τ ⟨2 * idx.1, by omega⟩) = v (τ ⟨2 * idx.1 + 1, by omega⟩)) →
    σ ∈ piecePerms (pieceOfCubePair n ρ γ π τ) := by
  classical
  intro k q m σ sbase v hmono
  have hval : pairAllValid n sbase τ = true := by
    rw [pairAllValid, decide_eq_true_eq]
    intro idx
    dsimp only [pairValid, pairU, pairV]
    by_cases hgt : n / 2 < (τ ⟨2 * idx.1, by omega⟩).1 ∧ n / 2 < (τ ⟨2 * idx.1 + 1, by omega⟩).1
    · simp only [hgt, and_self, ↓reduceIte, decide_eq_true_eq]
      have hm := hmono idx
      have h1 : ¬ (τ ⟨2 * idx.1, by omega⟩).1 < k := by omega
      have h2 : ¬ (τ ⟨2 * idx.1, by omega⟩).1 = k := by omega
      have h3 : ¬ (τ ⟨2 * idx.1 + 1, by omega⟩).1 < k := by omega
      have h4 : ¬ (τ ⟨2 * idx.1 + 1, by omega⟩).1 = k := by omega
      dsimp only [v] at hm
      rw [dif_neg h1, if_neg h2, dif_neg h3, if_neg h4] at hm
      exact decide_eq_true hm
    · simp only [hgt, ↓reduceIte]
  simp only [piecePerms, Finset.mem_image, Finset.mem_univ, true_and]
  let yOf (sl : Fin (pairFreeSet n τ).card) : Bool :=
    v (τ ⟨2 * ((pairFreeEquiv n τ).symm sl).1.1, by omega⟩)
  let y : Fin q → Bool := fun slot =>
    if hs : slot.1 < (pairFreeSet n τ).card then yOf ⟨slot.1, hs⟩ else false
  refine ⟨y, ?_⟩
  rw [pieceOfCubePair_eval n ρ γ π τ hval y]
  change cubeEval n ρ γ π (pairXOf n sbase τ y) = cubeEval n ρ γ π x
  congr 1
  ext t
  let i : Fin (2 * m) := ⟨t.1, by omega⟩
  let idx : Fin m := pairOfBit n τ i
  have hvi : v i = v (τ ⟨2 * idx.1, by omega⟩) := by
    have hpos : (τ.symm i).1 = 2 * idx.1 ∨ (τ.symm i).1 = 2 * idx.1 + 1 := by
      dsimp only [idx, pairOfBit]; omega
    rcases hpos with he | ho
    · have : (⟨2 * idx.1, by omega⟩ : Fin (2 * m)) = τ.symm i := Fin.ext he.symm
      rw [this, Equiv.apply_symm_apply]
    · have : (⟨2 * idx.1 + 1, by omega⟩ : Fin (2 * m)) = τ.symm i := Fin.ext ho.symm
      rw [hmono idx, this, Equiv.apply_symm_apply]
  have hvi_x : v i = x t := by
    have ht : t.1 < k := t.2
    dsimp only [v, i]
    rw [dif_pos ht]
  change pairBitVal n sbase τ y i = x t
  dsimp only [pairBitVal, pairFreeSlot]
  by_cases hfree : idx ∈ pairFreeSet n τ
  · simp only [show pairOfBit n τ i = idx from rfl, hfree, ↓reduceDIte]
    have hlt : (pairFreeEquiv n τ ⟨idx, hfree⟩).1 < (pairFreeSet n τ).card :=
      (pairFreeEquiv n τ ⟨idx, hfree⟩).2
    simp only [y, hlt, ↓reduceDIte]
    have hsl : (⟨(pairFreeEquiv n τ ⟨idx, hfree⟩).1, hlt⟩ : Fin (pairFreeSet n τ).card) =
        pairFreeEquiv n τ ⟨idx, hfree⟩ := by ext; rfl
    rw [congrArg yOf hsl]
    dsimp only [yOf]
    have hval_idx : ((pairFreeEquiv n τ).symm (pairFreeEquiv n τ ⟨idx, hfree⟩)).1.1 = idx.1 :=
      congrArg (fun a => a.1.1) (Equiv.symm_apply_apply (pairFreeEquiv n τ) ⟨idx, hfree⟩)
    have hfin2 : (⟨2 * ((pairFreeEquiv n τ).symm (pairFreeEquiv n τ ⟨idx, hfree⟩)).1.1, by omega⟩ : Fin (2 * m)) =
        ⟨2 * idx.1, by omega⟩ := Fin.ext (by simp [hval_idx])
    rw [hfin2, ← hvi, hvi_x]
  · simp only [show pairOfBit n τ i = idx from rfl, hfree, ↓reduceDIte, pairFixedVal, pairU, pairV]
    rw [← hvi_x, hvi]
    by_cases hu : n / 2 < (τ ⟨2 * idx.1, by omega⟩).1
    · rw [if_pos hu]
      have h1 : ¬ (τ ⟨2 * idx.1, by omega⟩).1 < k := by omega
      have h2 : ¬ (τ ⟨2 * idx.1, by omega⟩).1 = k := by omega
      simp [v, h1, h2]
    · rw [if_neg hu]
      have hvgt : k < (τ ⟨2 * idx.1 + 1, by omega⟩).1 := by
        simp only [pairFreeSet, pairIsFree, pairU, pairV, Finset.mem_filter, Finset.mem_univ, true_and,
          decide_eq_true_eq, not_and, Fin.le_iff_val_le_val] at hfree
        have h1 : (τ ⟨2 * idx.1, by omega⟩).1 ≤ n / 2 := by omega
        have h2 := hfree h1
        omega
      rw [hmono idx]
      have h1 : ¬ (τ ⟨2 * idx.1 + 1, by omega⟩).1 < k := by omega
      have h2 : ¬ (τ ⟨2 * idx.1 + 1, by omega⟩).1 = k := by omega
      simp [v, h1, h2]

private lemma exists_piece_cover (n d : ℕ)
    (hbound : 8 * (n + 1) * n.factorial ≤ 2 ^ (d + (n + 2) / 4)) :
    ∃ (P : (Fin d → Bool) → Piece n ((n + 2) / 4)),
      ∀ σ : Equiv.Perm (Fin n), ∃ α : Fin d → Bool, σ ∈ piecePerms (P α) := by
  classical
  let k := n / 2
  let r := n - k
  let q := (n + 2) / 4
  let m := q + 1

  let Idx := Equiv.Perm (Fin r) × Equiv.Perm (Fin r) × Equiv.Perm (Fin k) × Equiv.Perm (Fin (2 * m))
  let fam : Idx → Finset (Equiv.Perm (Fin n)) :=
    fun p => piecePerms (pieceOfCubePair n p.1 p.2.1 p.2.2.1 p.2.2.2)
  have hcard_idx : Fintype.card Idx = r.factorial * r.factorial * k.factorial * (2 * m).factorial := by
    simp [Idx, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, mul_assoc]
  have hcard_idx_pos : 0 < Fintype.card Idx := by
    rw [hcard_idx]; positivity

  have hcov_cnt : ∀ σ : Equiv.Perm (Fin n),
      2 ^ q * Fintype.card Idx ≤
        8 * n.factorial * (Finset.univ.filter (fun p : Idx => σ ∈ fam p)).card := by
    intro σ
    let h := (Finset.univ.filter (fun t : Fin k => k ≤ (σ ⟨t.1, by omega⟩).1)).card
    let goodCubes := Finset.univ.filter (fun c : Equiv.Perm (Fin r) × Equiv.Perm (Fin r) × Equiv.Perm (Fin k) =>
      ∃ x : Fin k → Bool, cubeEval n c.1 c.2.1 c.2.2 x = σ)
    have hgoodCubes_card : goodCubes.card = (r - h).factorial * h.factorial :=
      card_cubes_covering n σ

    have hper_cube : ∀ c ∈ goodCubes,
        (2 * m).factorial ≤ 2 ^ m * (Finset.univ.filter (fun τ : Equiv.Perm (Fin (2 * m)) =>
          σ ∈ fam (c.1, c.2.1, c.2.2, τ))).card := by
      intro c hc
      obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hc).2
      let sbase : Bool := decide (Equiv.Perm.sign (cubeBase n c.1 c.2.1 c.2.2) = 1)
      let v : Fin (2 * m) → Bool := fun i =>
        if h1 : i.1 < k then x ⟨i.1, h1⟩
        else if i.1 = k then decide (Equiv.Perm.sign σ = 1)
        else padVal n sbase i.1

      have hv_even : (Finset.univ.filter (fun i : Fin (2 * m) => v i = true)).card % 2 = 0 := by

        have hsign_eq := (cubeEval_apply_and_sign n c.1 c.2.1 c.2.2 x).2.2
        rw [hx] at hsign_eq
        let S_sw : Finset (Fin (2 * m)) := Finset.univ.filter (fun i => i.1 < k)
        let S_pad : Finset (Fin (2 * m)) := Finset.univ.filter (fun i => k < i.1)
        have huniv3 : (Finset.univ : Finset (Fin (2 * m))) = insert ⟨k, by omega⟩ (S_sw ∪ S_pad) := by
          ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, S_sw, S_pad,
            Finset.mem_filter, true_and, true_iff]
          by_cases h1 : i.1 < k
          · right; left; exact h1
          · by_cases h2 : k < i.1
            · right; right; exact h2
            · left; ext; dsimp only; omega
        have hdisj_sp : Disjoint S_sw S_pad := by
          rw [Finset.disjoint_left]; intro i h1 h2
          simp only [S_sw, S_pad, Finset.mem_filter] at h1 h2; omega
        have hnot_k : (⟨k, by omega⟩ : Fin (2 * m)) ∉ S_sw ∪ S_pad := by simp [S_sw, S_pad]
        have hsum_z2 : ((Finset.univ.filter (fun i : Fin (2 * m) => v i = true)).card : ZMod 2) = 0 := by
          rw [← Finset.sum_boole, huniv3, Finset.sum_insert hnot_k, Finset.sum_union hdisj_sp]
          have hsum_pad : (∑ i ∈ S_pad, if v i = true then (1 : ZMod 2) else 0) = if sbase then 1 else 0 := by
            have hcongr : ∀ i ∈ S_pad, (if v i = true then (1 : ZMod 2) else 0) =
                if i.1 = k + 1 then (if sbase then 1 else 0) else 0 := by
              intro i hi
              have hgt : k < i.1 := (Finset.mem_filter.mp hi).2
              have h1 : ¬ i.1 < k := by omega
              have h2 : ¬ i.1 = k := by omega
              have hv_eq : v i = padVal n sbase i.1 := by
                dsimp only [v]; rw [dif_neg h1, if_neg h2]
              rw [hv_eq]
              dsimp only [padVal, k]
              by_cases hi1 : i.1 = n / 2 + 1 <;> by_cases hs : sbase = true <;> simp [hi1, hs]
            rw [Finset.sum_congr rfl hcongr]
            have hk1_mem : (⟨k + 1, by omega⟩ : Fin (2 * m)) ∈ S_pad := by simp [S_pad]
            rw [Finset.sum_eq_single ⟨k + 1, by omega⟩]
            · simp
            · intro i _ hne; have : i.1 ≠ k + 1 := fun h => hne (Fin.ext h); simp [this]
            · intro h; exact (h hk1_mem).elim
          have hsum_sw : (∑ i ∈ S_sw, if v i = true then (1 : ZMod 2) else 0) =
              ((Finset.univ.filter (fun t : Fin k => x t = true)).card : ZMod 2) := by
            rw [Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro i1 _ i2 _ hEq; exact Fin.ext (by simpa using congrArg Fin.val hEq)
            · intro t _; exact ⟨⟨t.1, by omega⟩, by simp [S_sw, t.2], by ext; rfl⟩
            · intro i hi; simp [v, (Finset.mem_filter.mp hi).2]
          have hvk : (if v ⟨k, by omega⟩ = true then (1 : ZMod 2) else 0) =
              if Equiv.Perm.sign σ = 1 then 1 else 0 := by
            simp [v]
          rw [hsum_pad, hsum_sw, hvk]
          let cnt := (Finset.univ.filter (fun t : Fin k => x t = true)).card
          have hmod : cnt % 2 = 0 ∨ cnt % 2 = 1 := Nat.mod_two_eq_zero_or_one cnt
          rcases hmod with he | ho
          · have hpow : (-1 : ℤˣ) ^ cnt = 1 := by
              rw [← Nat.div_add_mod cnt 2, he, add_zero, pow_mul]; simp
            have hz : (cnt : ZMod 2) = 0 := by
              rw [ZMod.natCast_eq_zero_iff]; exact Nat.dvd_of_mod_eq_zero he
            rw [hpow, mul_one] at hsign_eq
            rw [hz, zero_add]
            rcases Int.units_eq_one_or (Equiv.Perm.sign (cubeBase n c.1 c.2.1 c.2.2)) with hsb | hsb
            · simp [sbase, hsign_eq, hsb]; decide
            · simp [sbase, hsign_eq, hsb]
          · have hpow : (-1 : ℤˣ) ^ cnt = -1 := by
              rw [← Nat.div_add_mod cnt 2, ho, pow_add, pow_mul]; simp
            have hz : (cnt : ZMod 2) = 1 := by
              rw [← Nat.div_add_mod cnt 2, ho]; push_cast
              have : (2 : ZMod 2) = 0 := rfl; simp [this]
            rw [hpow] at hsign_eq
            rw [hz]
            rcases Int.units_eq_one_or (Equiv.Perm.sign (cubeBase n c.1 c.2.1 c.2.2)) with hsb | hsb
            · simp [sbase, hsign_eq, hsb]; decide
            · simp [sbase, hsign_eq, hsb]; decide
        exact Nat.mod_eq_zero_of_dvd (ZMod.natCast_eq_zero_iff_even.mp hsum_z2).two_dvd
      let a := (Finset.univ.filter (fun i : Fin (2 * m) => v i = true)).card / 2
      have hv_2a : (Finset.univ.filter (fun i : Fin (2 * m) => v i = true)).card = 2 * a := by omega
      have ha_le : a ≤ m := by
        have hle := Finset.card_le_univ (Finset.univ.filter (fun i : Fin (2 * m) => v i = true))
        rw [Fintype.card_fin] at hle; omega
      have hsub_τ : Finset.univ.filter (fun τ : Equiv.Perm (Fin (2 * m)) =>
          ∀ idx : Fin m, v (τ ⟨2 * idx.1, by omega⟩) = v (τ ⟨2 * idx.1 + 1, by omega⟩)) ⊆
          Finset.univ.filter (fun τ : Equiv.Perm (Fin (2 * m)) => σ ∈ fam (c.1, c.2.1, c.2.2, τ)) := by
        intro τ hτ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
        rw [← hx]
        exact mem_pieceOfCubePair n c.1 c.2.1 c.2.2 x τ (by simpa [v, hx] using hτ)
      have hmono_card := card_perm_with_even_pairs m a v hv_2a
      have hcard_le := Finset.card_le_card hsub_τ
      rw [hmono_card] at hcard_le
      have hbinom := binom_pair_bound m a ha_le
      have hfact_id : (2 * m).choose (2 * a) * (2 * a).factorial * (2 * (m - a)).factorial = (2 * m).factorial := by
        have h1 := Nat.choose_mul_factorial_mul_factorial (show 2 * a ≤ 2 * m by omega)
        have h2 : 2 * m - 2 * a = 2 * (m - a) := by omega
        rwa [h2] at h1
      calc (2 * m).factorial
          = (2 * m).choose (2 * a) * (2 * a).factorial * (2 * (m - a)).factorial := hfact_id.symm
        _ ≤ (2 ^ m * m.choose a) * (2 * a).factorial * (2 * (m - a)).factorial :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hbinom)
        _ = 2 ^ m * (m.choose a * (2 * a).factorial * (2 * (m - a)).factorial) := by ring
        _ ≤ 2 ^ m * (Finset.univ.filter (fun τ : Equiv.Perm (Fin (2 * m)) =>
            σ ∈ fam (c.1, c.2.1, c.2.2, τ))).card := Nat.mul_le_mul_left _ hcard_le

    have hsum_cubes : goodCubes.card * (2 * m).factorial ≤
        2 ^ m * (Finset.univ.filter (fun p : Idx => σ ∈ fam p)).card := by
      have h1 : (∑ _c ∈ goodCubes, (2 * m).factorial) ≤
          ∑ c ∈ goodCubes, 2 ^ m * (Finset.univ.filter (fun τ : Equiv.Perm (Fin (2 * m)) =>
            σ ∈ fam (c.1, c.2.1, c.2.2, τ))).card := Finset.sum_le_sum hper_cube
      rw [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum] at h1
      refine le_trans h1 (Nat.mul_le_mul_left _ ?_)
      rw [← Finset.card_sigma]
      let toIdx : (Σ c : Equiv.Perm (Fin r) × Equiv.Perm (Fin r) × Equiv.Perm (Fin k),
          Equiv.Perm (Fin (2 * m))) → Idx := fun s => (s.1.1, s.1.2.1, s.1.2.2, s.2)
      have hinj : Function.Injective toIdx := by
        rintro ⟨⟨a1, b1, c1⟩, d1⟩ ⟨⟨a2, b2, c2⟩, d2⟩ hEq
        simp only [toIdx, Prod.mk.injEq] at hEq
        rcases hEq with ⟨rfl, rfl, rfl, rfl⟩; rfl
      have hsub : (goodCubes.sigma fun c => Finset.univ.filter (fun τ : Equiv.Perm (Fin (2 * m)) =>
          σ ∈ fam (c.1, c.2.1, c.2.2, τ))).image toIdx ⊆
          Finset.univ.filter (fun p : Idx => σ ∈ fam p) := by
        intro p hp
        obtain ⟨⟨c, τ⟩, hmem, rfl⟩ := Finset.mem_image.mp hp
        rw [Finset.mem_sigma] at hmem
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hmem.2).2⟩
      rw [← Finset.card_image_of_injective _ hinj]
      exact Finset.card_le_card hsub

    have hstage1 : 2 ^ k * (r.factorial * r.factorial * k.factorial) ≤
        2 * n.factorial * ((r - h).factorial * h.factorial) := by
      have hh_le : h ≤ r := by
        have hle := Finset.card_le_univ (Finset.univ.filter (fun t : Fin k => k ≤ (σ ⟨t.1, by omega⟩).1))
        rw [Fintype.card_fin] at hle; omega
      have hrh : r.choose h * h.factorial * (r - h).factorial = r.factorial :=
        Nat.choose_mul_factorial_mul_factorial hh_le
      have hnk : n.choose k * k.factorial * r.factorial = n.factorial :=
        Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ n)
      have hbin : 2 ^ k * r.choose h ≤ 2 * n.choose k := by
        rcases Nat.even_or_odd' n with ⟨t, rfl | rfl⟩
        · have hk : 2 * t / 2 = t := by omega
          have hr : 2 * t - t = t := by omega
          dsimp only [k, r]; rw [hk, hr]
          exact binom_even_bound t h
        · have hk : (2 * t + 1) / 2 = t := by omega
          have hr : 2 * t + 1 - t = t + 1 := by omega
          dsimp only [k, r]; rw [hk, hr]
          exact binom_odd_bound t h
      calc 2 ^ k * (r.factorial * r.factorial * k.factorial)
          = 2 ^ k * ((r.choose h * h.factorial * (r - h).factorial) * r.factorial * k.factorial) := by rw [hrh]
        _ = (2 ^ k * r.choose h) * (k.factorial * r.factorial) * ((r - h).factorial * h.factorial) := by ring
        _ ≤ (2 * n.choose k) * (k.factorial * r.factorial) * ((r - h).factorial * h.factorial) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hbin)
        _ = 2 * (n.choose k * k.factorial * r.factorial) * ((r - h).factorial * h.factorial) := by ring
        _ = 2 * n.factorial * ((r - h).factorial * h.factorial) := by rw [hnk]

    have hqm : q + m ≤ k + 2 := by omega
    have hpow_le : 2 ^ (q + m) ≤ 4 * 2 ^ k := by
      have : 4 * 2 ^ k = 2 ^ (k + 2) := by rw [pow_succ, pow_succ]; ring
      rw [this]
      exact Nat.pow_le_pow_right (by omega) hqm
    have hmul_all : 2 ^ m * (2 ^ q * Fintype.card Idx) ≤
        2 ^ m * (8 * n.factorial * (Finset.univ.filter (fun p : Idx => σ ∈ fam p)).card) := by
      calc 2 ^ m * (2 ^ q * Fintype.card Idx)
          = 2 ^ (q + m) * (r.factorial * r.factorial * k.factorial) * (2 * m).factorial := by
              rw [hcard_idx, pow_add]; ring
        _ ≤ (4 * 2 ^ k) * (r.factorial * r.factorial * k.factorial) * (2 * m).factorial :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpow_le)
        _ = 4 * (2 ^ k * (r.factorial * r.factorial * k.factorial)) * (2 * m).factorial := by ring
        _ ≤ 4 * (2 * n.factorial * ((r - h).factorial * h.factorial)) * (2 * m).factorial :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hstage1)
        _ = 8 * n.factorial * (goodCubes.card * (2 * m).factorial) := by rw [hgoodCubes_card]; ring
        _ ≤ 8 * n.factorial * (2 ^ m * (Finset.univ.filter (fun p : Idx => σ ∈ fam p)).card) :=
            Nat.mul_le_mul_left _ hsum_cubes
        _ = 2 ^ m * (8 * n.factorial * (Finset.univ.filter (fun p : Idx => σ ∈ fam p)).card) := by ring
    exact Nat.le_of_mul_le_mul_left hmul_all (by positivity)

  let Wstar : ℚ := (8 * (n.factorial : ℚ)) / (2 ^ q : ℕ)
  let wt : Idx → ℚ := fun _ => Wstar / (Fintype.card Idx : ℕ)
  have hwt_nn : ∀ p : Idx, 0 ≤ wt p := fun _ => by dsimp only [wt, Wstar]; positivity
  have hwt_sum : (∑ p : Idx, wt p) ≤ Wstar := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hne : ((Fintype.card Idx : ℕ) : ℚ) ≠ 0 := by positivity
    change ((Fintype.card Idx : ℕ) : ℚ) * (Wstar / (Fintype.card Idx : ℕ)) ≤ Wstar
    rw [mul_div_cancel₀ _ hne]
  have hfrac : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
      (1 : ℚ) ≤ ∑ p : Idx, if σ ∈ fam p then wt p else 0 := by
    intro σ _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hq_cnt : ((2 ^ q : ℕ) : ℚ) * (Fintype.card Idx : ℕ) ≤
        (8 : ℚ) * (n.factorial : ℕ) * ((Finset.univ.filter (fun p : Idx => σ ∈ fam p)).card : ℕ) := by
      exact_mod_cast hcov_cnt σ
    have hpos : (0 : ℚ) < ((2 ^ q : ℕ) : ℚ) * (Fintype.card Idx : ℕ) := by positivity
    dsimp only [wt, Wstar]
    rw [div_div]
    rw [← mul_div_assoc, le_div_iff₀ hpos, one_mul]
    linarith
  obtain ⟨S, hScov, hScard⟩ := greedy_set_cover Finset.univ fam wt q Wstar
    (fun p => piecePerms_card_le _) hwt_nn hfrac hwt_sum
  have hS_le_2d : S.card ≤ 2 ^ d := by
    have hq_le_n : (q : ℚ) + 1 ≤ (n : ℚ) + 1 := by
      have : q ≤ n := by omega
      exact_mod_cast (by omega : q + 1 ≤ n + 1)
    have h1 : (S.card : ℚ) ≤ ((n : ℚ) + 1) * Wstar :=
      le_trans hScard (mul_le_mul_of_nonneg_right hq_le_n (by dsimp only [Wstar]; positivity))
    have hpos2q : (0 : ℚ) < (2 ^ q : ℕ) := by positivity
    have h2 : (S.card : ℚ) * (2 ^ q : ℕ) ≤ (8 * (n + 1) * n.factorial : ℕ) := by
      have h1' : (S.card : ℚ) * (2 ^ q : ℕ) ≤ ((n : ℚ) + 1) * (8 * (n.factorial : ℚ)) := by
        dsimp only [Wstar] at h1
        rw [← mul_div_assoc, le_div_iff₀ hpos2q] at h1
        exact h1
      push_cast at h1' ⊢
      linarith
    have h3 : (S.card : ℕ) * 2 ^ q ≤ 8 * (n + 1) * n.factorial := by exact_mod_cast h2
    have h4 : S.card * 2 ^ q ≤ 2 ^ d * 2 ^ q := by
      calc S.card * 2 ^ q ≤ 8 * (n + 1) * n.factorial := h3
        _ ≤ 2 ^ (d + q) := hbound
        _ = 2 ^ d * 2 ^ q := pow_add 2 d q
    exact Nat.le_of_mul_le_mul_right h4 (by positivity)
  have hS_ne : S.Nonempty := by
    obtain ⟨p0, hp0, _⟩ := hScov 1 (Finset.mem_univ _)
    exact ⟨p0, hp0⟩
  obtain ⟨p0, hp0⟩ := hS_ne
  let eS : Fin S.card ≃ { p : Idx // p ∈ S } :=
    ((Fintype.equivFin { p : Idx // p ∈ S }).trans (finCongr (Fintype.card_coe S))).symm
  let eD : (Fin d → Bool) ≃ Fin (2 ^ d) :=
    (Fintype.equivFin (Fin d → Bool)).trans (finCongr (by simp))
  let assign : (Fin d → Bool) → Idx := fun α =>
    if hlt : (eD α).1 < S.card then (eS ⟨(eD α).1, hlt⟩).1 else p0
  refine ⟨fun α => pieceOfCubePair n (assign α).1 (assign α).2.1 (assign α).2.2.1 (assign α).2.2.2, ?_⟩
  intro σ
  obtain ⟨p, hpS, hpσ⟩ := hScov σ (Finset.mem_univ _)
  let idxS : Fin S.card := eS.symm ⟨p, hpS⟩
  let α : Fin d → Bool := eD.symm ⟨idxS.1, lt_of_lt_of_le idxS.2 hS_le_2d⟩
  have hassign : assign α = p := by
    dsimp only [assign, α]
    rw [Equiv.apply_symm_apply]
    simp only [idxS.2, ↓reduceDIte]
    have hfin : (⟨idxS.1, idxS.2⟩ : Fin S.card) = idxS := by ext; rfl
    rw [hfin, Equiv.apply_symm_apply]
  refine ⟨α, ?_⟩
  dsimp only
  rw [hassign]
  exact hpσ

private inductive VNode (n d q : ℕ) : Type
  | sel (i : Fin d)
  | negS (i : Fin d)
  | negSc (i : Fin d)
  | port (z : Port n)
  | portBar (z : Port n)
  | offS (α : Fin d → Bool)
  | offSc (α : Fin d → Bool)
  | onS (α : Fin d → Bool)
  | onSc (α : Fin d → Bool)
  | swU (α : Fin d → Bool) (t : Fin q)
  | swV (α : Fin d → Bool) (t : Fin q)
  deriving DecidableEq

private instance instFintypeVNode (n d q : ℕ) : Fintype (VNode n d q) := by
  let e : VNode n d q ≃
      (Fin d ⊕ Fin d ⊕ Fin d) ⊕ (Port n ⊕ Port n) ⊕
      ((Fin d → Bool) ⊕ (Fin d → Bool) ⊕ (Fin d → Bool) ⊕ (Fin d → Bool)) ⊕
      (((Fin d → Bool) × Fin q) ⊕ ((Fin d → Bool) × Fin q)) :=
    { toFun := fun v => match v with
        | .sel i => Sum.inl (Sum.inl i)
        | .negS i => Sum.inl (Sum.inr (Sum.inl i))
        | .negSc i => Sum.inl (Sum.inr (Sum.inr i))
        | .port z => Sum.inr (Sum.inl (Sum.inl z))
        | .portBar z => Sum.inr (Sum.inl (Sum.inr z))
        | .offS α => Sum.inr (Sum.inr (Sum.inl (Sum.inl α)))
        | .offSc α => Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl α))))
        | .onS α => Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl α)))))
        | .onSc α => Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr α)))))
        | .swU α t => Sum.inr (Sum.inr (Sum.inr (Sum.inl (α, t))))
        | .swV α t => Sum.inr (Sum.inr (Sum.inr (Sum.inr (α, t))))
      invFun := fun x => match x with
        | Sum.inl (Sum.inl i) => .sel i
        | Sum.inl (Sum.inr (Sum.inl i)) => .negS i
        | Sum.inl (Sum.inr (Sum.inr i)) => .negSc i
        | Sum.inr (Sum.inl (Sum.inl z)) => .port z
        | Sum.inr (Sum.inl (Sum.inr z)) => .portBar z
        | Sum.inr (Sum.inr (Sum.inl (Sum.inl α))) => .offS α
        | Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl α)))) => .offSc α
        | Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl α))))) => .onS α
        | Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr α))))) => .onSc α
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl (α, t)))) => .swU α t
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (α, t)))) => .swV α t
      left_inv := fun v => by cases v <;> rfl
      right_inv := fun x => by
        rcases x with (i | i | i) | (z | z) | (α | α | α | α) | (⟨α, t⟩ | ⟨α, t⟩) <;> rfl }
  exact Fintype.ofEquiv _ e.symm

private lemma upper_bound_part2 (n d : ℕ)
    (hbound : 8 * (n + 1) * n.factorial ≤ 2 ^ (d + (n + 2) / 4)) :
    ∃ (N : ℕ) (G : Finset (Fin N × Fin N)) (w : Fin N → ℕ)
      (p : Port n → Fin N) (D S I O : Finset (Fin N)),
      D.card ≤ d ∧ (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)) ∧
      (∃ R C U T : Finset (Fin n), R.card + C.card ≤ 0 ∧
        ∀ i, i ∉ R → ∀ j, j ∉ C → p (some (i, j)) ∉ D →
          (p (some (i, j)) ∈ S ↔ (i ∈ U ↔ j ∈ T))) ∧
      (I = ∅ ∧ O = ∅ ∧ Function.Injective p ∧
        (∀ z, p z ∉ D) ∧ (∀ v, 0 < w v) ∧ ∀ e ∈ G, e.1 < e.2) ∧
      ∀ X : Finset (Port n),
        (∃ σ : Equiv.Perm (Fin n), (∀ i j, some (i, j) ∈ X ↔ σ i = j) ∧
          (none ∈ X ↔ Equiv.Perm.sign σ = -1)) ↔
        ∃ C : Finset (Fin N),
          (∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧
          (∀ B : Finset (Fin N), (∀ e ∈ G, e.1 ∈ B ∨ e.2 ∈ B) → C.sum w ≤ B.sum w) ∧
          I ⊆ C ∧ Disjoint O C ∧ ∀ z, (z ∈ X ↔ p z ∈ C) := by
  classical
  let q := (n + 2) / 4
  obtain ⟨P, hPcov⟩ := exists_piece_cover n d hbound
  let Wsel : ℕ := 2 ^ d * (q + 2) + 1
  let isSNode : VNode n d q → Bool := fun v =>
    match v with
    | .sel _ => true
    | .negS _ => true
    | .negSc _ => false
    | .port z => isPortS n z
    | .portBar z => !(isPortS n z)
    | .offS _ => true
    | .offSc _ => false
    | .onS _ => true
    | .onSc _ => false
    | .swU _ _ => true
    | .swV _ _ => false
  let isDNode : VNode n d q → Bool := fun v =>
    match v with
    | .sel _ => true
    | _ => false
  let wtNode : VNode n d q → ℕ := fun v =>
    match v with
    | .sel _ => 2 * Wsel
    | .negS _ => Wsel
    | .negSc _ => Wsel
    | .port _ => 1
    | .portBar _ => 1
    | .offS _ => q + 2
    | .offSc _ => q + 2
    | .onS _ => q + 1
    | .onSc _ => q + 1
    | .swU _ _ => 1
    | .swV _ _ => 1

  let dirEdge : VNode n d q → VNode n d q → Prop := fun u v =>

    (∃ i : Fin d, u = .sel i ∧ (v = .negS i ∨ v = .negSc i)) ∨

    (∃ z : Port n, u = .port z ∧ v = .portBar z) ∨

    (∃ (α : Fin d → Bool) (i : Fin d),
      (α i = true ∧ u = .sel i ∧ (v = .offS α ∨ v = .offSc α)) ∨
      (α i = false ∧ ((u = .negSc i ∧ v = .offS α) ∨ (u = .negS i ∧ v = .offSc α)))) ∨

    (∃ α : Fin d → Bool, (u = .offS α ∧ v = .onSc α) ∨ (u = .offSc α ∧ v = .onS α)) ∨
    (∃ (α : Fin d → Bool) (t : Fin q),
      (u = .onSc α ∧ v = .swU α t) ∨ (u = .onS α ∧ v = .swV α t) ∨ (u = .swU α t ∧ v = .swV α t)) ∨

    (∃ (α : Fin d → Bool) (z : Port n),
      (z ∈ (P α).fix1 ∧ ((isPortS n z = true ∧ u = .offSc α ∧ v = .port z) ∨
                         (isPortS n z = false ∧ u = .offS α ∧ v = .port z))) ∨
      (z ∈ (P α).fix0 ∧ ((isPortS n z = true ∧ u = .offS α ∧ v = .portBar z) ∨
                         (isPortS n z = false ∧ u = .offSc α ∧ v = .portBar z)))) ∨

    (∃ (α : Fin d → Bool) (t : Fin q) (z : Port n),
      (z ∈ (P α).sw0 t ∧ ((u = .swV α t ∧ v = .port z) ∨ (u = .swU α t ∧ v = .portBar z))) ∨
      (z ∈ (P α).sw1 t ∧ ((u = .swU α t ∧ v = .port z) ∨ (u = .swV α t ∧ v = .portBar z))))

  have hdir_bip : ∀ u v : VNode n d q, dirEdge u v →
      u ≠ v ∧ (isDNode u = false → isDNode v = false → isSNode u ≠ isSNode v) := by
    intro u v huv
    rcases huv with
      ⟨i, rfl, rfl | rfl⟩ |
      ⟨z, rfl, rfl⟩ |
      ⟨α, i, ⟨_, rfl, rfl | rfl⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩⟩ |
      ⟨α, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨α, t, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨α, z, ⟨_, ⟨hS, rfl, rfl⟩ | ⟨hS, rfl, rfl⟩⟩ | ⟨_, ⟨hS, rfl, rfl⟩ | ⟨hS, rfl, rfl⟩⟩⟩ |
      ⟨α, t, z, ⟨hz0, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨hz1, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩⟩
    · exact ⟨by simp, by simp [isDNode]⟩
    · exact ⟨by simp, by simp [isDNode]⟩
    · exact ⟨by simp, fun _ _ => by simp [isSNode]⟩
    · exact ⟨by simp, by simp [isDNode]⟩
    · exact ⟨by simp, by simp [isDNode]⟩
    · exact ⟨by simp, by simp [isSNode]⟩
    · exact ⟨by simp, by simp [isSNode]⟩
    · exact ⟨by simp, by simp [isSNode]⟩
    · exact ⟨by simp, by simp [isSNode]⟩
    · exact ⟨by simp, by simp [isSNode]⟩
    · exact ⟨by simp, by simp [isSNode]⟩
    · exact ⟨by simp, by simp [isSNode]⟩
    · exact ⟨by simp, fun _ _ => by simp [isSNode, hS]⟩
    · exact ⟨by simp, fun _ _ => by simp [isSNode, hS]⟩
    · exact ⟨by simp, fun _ _ => by simp [isSNode, hS]⟩
    · exact ⟨by simp, fun _ _ => by simp [isSNode, hS]⟩
    · have hS := (P α).sw0_shore t z hz0
      exact ⟨by simp, fun _ _ => by simp [isSNode, hS]⟩
    · have hS := (P α).sw0_shore t z hz0
      exact ⟨by simp, fun _ _ => by simp [isSNode, hS]⟩
    · have hS := (P α).sw1_shore t z hz1
      exact ⟨by simp, fun _ _ => by simp [isSNode, hS]⟩
    · have hS := (P α).sw1_shore t z hz1
      exact ⟨by simp, fun _ _ => by simp [isSNode, hS]⟩

  let OPT : ℕ := 2 * d * Wsel + Fintype.card (Port n) + (2 ^ d - 1) * (4 * q + 4) + (3 * q + 2)
  let covN (C : Finset (VNode n d q)) : Prop := ∀ u v, dirEdge u v → u ∈ C ∨ v ∈ C

  let selBlock (i : Fin d) : Finset (VNode n d q) := {.sel i, .negS i, .negSc i}
  let portBlock (z : Port n) : Finset (VNode n d q) := {.port z, .portBar z}
  let pieceBlock (α : Fin d → Bool) : Finset (VNode n d q) :=
    {.offS α, .offSc α, .onS α, .onSc α} ∪
    (Finset.univ.image (fun t : Fin q => VNode.swU α t)) ∪
    (Finset.univ.image (fun t : Fin q => VNode.swV α t))
  have hsum_decomp : ∀ C : Finset (VNode n d q),
      C.sum wtNode =
        (∑ i : Fin d, (C ∩ selBlock i).sum wtNode) +
        (∑ z : Port n, (C ∩ portBlock z).sum wtNode) +
        (∑ α : Fin d → Bool, (C ∩ pieceBlock α).sum wtNode) := by
    intro C
    let A1 : Finset (VNode n d q) := Finset.univ.biUnion selBlock
    let A2 : Finset (VNode n d q) := Finset.univ.biUnion portBlock
    let A3 : Finset (VNode n d q) := Finset.univ.biUnion pieceBlock
    have huniv : (Finset.univ : Finset (VNode n d q)) = A1 ∪ A2 ∪ A3 := by
      ext v; simp only [Finset.mem_univ, Finset.mem_union, A1, A2, A3, Finset.mem_biUnion,
        selBlock, portBlock, pieceBlock, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
        true_and, true_iff]
      cases v with
      | sel i => left; left; exact ⟨i, Or.inl rfl⟩
      | negS i => left; left; exact ⟨i, Or.inr (Or.inl rfl)⟩
      | negSc i => left; left; exact ⟨i, Or.inr (Or.inr rfl)⟩
      | port z => left; right; exact ⟨z, Or.inl rfl⟩
      | portBar z => left; right; exact ⟨z, Or.inr rfl⟩
      | offS α => right; exact ⟨α, Or.inl (Or.inl (Or.inl rfl))⟩
      | offSc α => right; exact ⟨α, Or.inl (Or.inl (Or.inr (Or.inl rfl)))⟩
      | onS α => right; exact ⟨α, Or.inl (Or.inl (Or.inr (Or.inr (Or.inl rfl))))⟩
      | onSc α => right; exact ⟨α, Or.inl (Or.inl (Or.inr (Or.inr (Or.inr rfl))))⟩
      | swU α t => right; exact ⟨α, Or.inl (Or.inr ⟨t, rfl⟩)⟩
      | swV α t => right; exact ⟨α, Or.inr ⟨t, rfl⟩⟩
    have hd12 : Disjoint A1 A2 := by
      rw [Finset.disjoint_left]; intro v h1 h2
      simp only [A1, A2, selBlock, portBlock, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with ⟨_, rfl | rfl | rfl⟩ <;> rcases h2 with ⟨_, h | h⟩ <;> cases h
    have hd12_3 : Disjoint (A1 ∪ A2) A3 := by
      rw [Finset.disjoint_left]; intro v h1 h2
      simp only [A1, A2, A3, selBlock, portBlock, pieceBlock, Finset.mem_union, Finset.mem_biUnion,
        Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image] at h1 h2
      rcases h1 with ⟨_, rfl | rfl | rfl⟩ | ⟨_, rfl | rfl⟩ <;>
        rcases h2 with ⟨_, ((h | h | h | h) | ⟨_, h⟩) | ⟨_, h⟩⟩ <;> cases h
    have hCeq : C = (C ∩ A1) ∪ (C ∩ A2) ∪ (C ∩ A3) := by
      calc C = C ∩ Finset.univ := (Finset.inter_univ C).symm
        _ = C ∩ (A1 ∪ A2 ∪ A3) := by rw [huniv]
        _ = (C ∩ A1) ∪ (C ∩ A2) ∪ (C ∩ A3) := by
            ext v; simp only [Finset.mem_inter, Finset.mem_union]; tauto
    have hdisj_sel : ∀ i1 ∈ (Finset.univ : Finset (Fin d)), ∀ i2 ∈ (Finset.univ : Finset (Fin d)),
        i1 ≠ i2 → Disjoint (C ∩ selBlock i1) (C ∩ selBlock i2) := by
      intro i1 _ i2 _ hne; rw [Finset.disjoint_left]; intro v h1 h2
      have s1 := (Finset.mem_inter.mp h1).2; have s2 := (Finset.mem_inter.mp h2).2
      simp only [selBlock, Finset.mem_insert, Finset.mem_singleton] at s1 s2
      rcases s1 with rfl | rfl | rfl <;> rcases s2 with h | h | h <;> cases h <;> exact hne rfl
    have hdisj_port : ∀ z1 ∈ (Finset.univ : Finset (Port n)), ∀ z2 ∈ (Finset.univ : Finset (Port n)),
        z1 ≠ z2 → Disjoint (C ∩ portBlock z1) (C ∩ portBlock z2) := by
      intro z1 _ z2 _ hne; rw [Finset.disjoint_left]; intro v h1 h2
      have s1 := (Finset.mem_inter.mp h1).2; have s2 := (Finset.mem_inter.mp h2).2
      simp only [portBlock, Finset.mem_insert, Finset.mem_singleton] at s1 s2
      rcases s1 with rfl | rfl <;> rcases s2 with h | h <;> cases h <;> exact hne rfl
    have hdisj_piece : ∀ α1 ∈ (Finset.univ : Finset (Fin d → Bool)),
        ∀ α2 ∈ (Finset.univ : Finset (Fin d → Bool)),
        α1 ≠ α2 → Disjoint (C ∩ pieceBlock α1) (C ∩ pieceBlock α2) := by
      intro α1 _ α2 _ hne; rw [Finset.disjoint_left]; intro v h1 h2
      have s1 := (Finset.mem_inter.mp h1).2; have s2 := (Finset.mem_inter.mp h2).2
      simp only [pieceBlock, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image, Finset.mem_univ, true_and] at s1 s2
      rcases s1 with ((rfl | rfl | rfl | rfl) | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;>
        rcases s2 with ((h | h | h | h) | ⟨_, h⟩) | ⟨_, h⟩ <;> cases h <;> exact hne rfl
    have hCA1 : C ∩ A1 = Finset.univ.biUnion (fun i : Fin d => C ∩ selBlock i) := by
      ext v; simp [A1]
    have hCA2 : C ∩ A2 = Finset.univ.biUnion (fun z : Port n => C ∩ portBlock z) := by
      ext v; simp [A2]
    have hCA3 : C ∩ A3 = Finset.univ.biUnion (fun α : Fin d → Bool => C ∩ pieceBlock α) := by
      ext v; simp [A3]
    conv_lhs => rw [hCeq]
    rw [Finset.sum_union (hd12_3.mono (Finset.union_subset (Finset.inter_subset_right.trans Finset.subset_union_left)
          (Finset.inter_subset_right.trans Finset.subset_union_right)) Finset.inter_subset_right),
        Finset.sum_union (hd12.mono Finset.inter_subset_right Finset.inter_subset_right),
        hCA1, hCA2, hCA3,
        Finset.sum_biUnion hdisj_sel, Finset.sum_biUnion hdisj_port, Finset.sum_biUnion hdisj_piece]

  have hsel_lb : ∀ C : Finset (VNode n d q), covN C → ∀ i : Fin d,
      2 * Wsel ≤ (C ∩ selBlock i).sum wtNode ∧
      ((C ∩ selBlock i).sum wtNode = 2 * Wsel ↔
        ((.sel i ∈ C ∧ .negS i ∉ C ∧ .negSc i ∉ C) ∨
         (.sel i ∉ C ∧ .negS i ∈ C ∧ .negSc i ∈ C))) := by
    intro C hC i
    have h1 : VNode.sel i ∈ C ∨ VNode.negS i ∈ C := hC _ _ (Or.inl ⟨i, rfl, Or.inl rfl⟩)
    have h2 : VNode.sel i ∈ C ∨ VNode.negSc i ∈ C := hC _ _ (Or.inl ⟨i, rfl, Or.inr rfl⟩)
    have hsum : (C ∩ selBlock i).sum wtNode =
        (if VNode.sel i ∈ C then 2 * Wsel else 0) +
        (if VNode.negS i ∈ C then Wsel else 0) +
        (if VNode.negSc i ∈ C then Wsel else 0) := by
      have hne1 : (VNode.sel i : VNode n d q) ∉ ({VNode.negS i, VNode.negSc i} : Finset _) := by simp
      have hne2 : (VNode.negS i : VNode n d q) ∉ ({VNode.negSc i} : Finset _) := by simp
      have hfilt : (C ∩ selBlock i) = (selBlock i).filter (· ∈ C) := by
        ext v; simp [and_comm]
      rw [hfilt, Finset.sum_filter]
      simp only [selBlock, Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_singleton, wtNode]
      ring
    rw [hsum]
    by_cases hs : VNode.sel i ∈ C <;> by_cases hns : VNode.negS i ∈ C <;> by_cases hnsc : VNode.negSc i ∈ C <;>
      simp [hs, hns, hnsc] at h1 h2 ⊢ <;> omega
  have hport_lb : ∀ C : Finset (VNode n d q), covN C → ∀ z : Port n,
      1 ≤ (C ∩ portBlock z).sum wtNode ∧
      ((C ∩ portBlock z).sum wtNode = 1 ↔ (VNode.portBar z ∈ C ↔ VNode.port z ∉ C)) := by
    intro C hC z
    have h1 : VNode.port z ∈ C ∨ VNode.portBar z ∈ C := hC _ _ (Or.inr (Or.inl ⟨z, rfl, rfl⟩))
    have hsum : (C ∩ portBlock z).sum wtNode =
        (if VNode.port z ∈ C then 1 else 0) + (if VNode.portBar z ∈ C then 1 else 0) := by
      have hfilt : (C ∩ portBlock z) = (portBlock z).filter (· ∈ C) := by ext v; simp [and_comm]
      have hne : (VNode.port z : VNode n d q) ≠ VNode.portBar z := by intro h; cases h
      rw [hfilt, Finset.sum_filter]
      simp only [portBlock, Finset.sum_pair hne, wtNode]
    rw [hsum]
    by_cases hp : VNode.port z ∈ C <;> by_cases hpb : VNode.portBar z ∈ C <;>
      simp [hp, hpb] at h1 ⊢ <;> omega

  have hpiece_sum : ∀ (C : Finset (VNode n d q)) (α : Fin d → Bool),
      (C ∩ pieceBlock α).sum wtNode =
        (if VNode.offS α ∈ C then q + 2 else 0) +
        (if VNode.offSc α ∈ C then q + 2 else 0) +
        (if VNode.onS α ∈ C then q + 1 else 0) +
        (if VNode.onSc α ∈ C then q + 1 else 0) +
        (∑ t : Fin q, ((if VNode.swU α t ∈ C then 1 else 0) + (if VNode.swV α t ∈ C then 1 else 0))) := by
    intro C α
    have hfilt : C ∩ pieceBlock α = (pieceBlock α).filter (· ∈ C) := by ext v; simp [and_comm]
    rw [hfilt, Finset.sum_filter]
    let B0 : Finset (VNode n d q) := {.offS α, .offSc α, .onS α, .onSc α}
    let BU : Finset (VNode n d q) := Finset.univ.image (fun t : Fin q => VNode.swU α t)
    let BV : Finset (VNode n d q) := Finset.univ.image (fun t : Fin q => VNode.swV α t)
    have hd0U : Disjoint B0 BU := by
      rw [Finset.disjoint_left]; intro v h1 h2
      simp only [B0, BU, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
      rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with ⟨_, h⟩ <;> cases h
    have hd0U_V : Disjoint (B0 ∪ BU) BV := by
      rw [Finset.disjoint_left]; intro v h1 h2
      simp only [B0, BU, BV, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
      rcases h1 with (rfl | rfl | rfl | rfl) | ⟨_, rfl⟩ <;> rcases h2 with ⟨_, h⟩ <;> cases h
    change (B0 ∪ BU ∪ BV).sum _ = _
    rw [Finset.sum_union hd0U_V, Finset.sum_union hd0U]
    have hB0 : B0.sum (fun x => if x ∈ C then wtNode x else 0) =
        (if VNode.offS α ∈ C then q + 2 else 0) + (if VNode.offSc α ∈ C then q + 2 else 0) +
        (if VNode.onS α ∈ C then q + 1 else 0) + (if VNode.onSc α ∈ C then q + 1 else 0) := by
      have hne1 : (VNode.offS α : VNode n d q) ∉ ({VNode.offSc α, VNode.onS α, VNode.onSc α} : Finset _) := by simp
      have hne2 : (VNode.offSc α : VNode n d q) ∉ ({VNode.onS α, VNode.onSc α} : Finset _) := by simp
      have hne3 : (VNode.onS α : VNode n d q) ∉ ({VNode.onSc α} : Finset _) := by simp
      simp only [B0, Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_insert hne3,
        Finset.sum_singleton, wtNode]
      ring
    have hBU : BU.sum (fun x => if x ∈ C then wtNode x else 0) =
        ∑ t : Fin q, if VNode.swU α t ∈ C then 1 else 0 := by
      rw [Finset.sum_image (fun t1 _ t2 _ h => by cases h; rfl)]
    have hBV : BV.sum (fun x => if x ∈ C then wtNode x else 0) =
        ∑ t : Fin q, if VNode.swV α t ∈ C then 1 else 0 := by
      rw [Finset.sum_image (fun t1 _ t2 _ h => by cases h; rfl)]
    rw [hB0, hBU, hBV, Finset.sum_add_distrib]
    ring

  have hpiece_lb : ∀ C : Finset (VNode n d q), covN C → ∀ α : Fin d → Bool,
      (3 * q + 2 ≤ (C ∩ pieceBlock α).sum wtNode) ∧
      ((C ∩ pieceBlock α).sum wtNode = 3 * q + 2 ↔
        (VNode.offS α ∉ C ∧ VNode.offSc α ∉ C ∧ VNode.onS α ∈ C ∧ VNode.onSc α ∈ C ∧
         ∀ t : Fin q, (VNode.swU α t ∈ C ∧ VNode.swV α t ∉ C) ∨ (VNode.swU α t ∉ C ∧ VNode.swV α t ∈ C))) ∧
      (VNode.offS α ∈ C → VNode.offSc α ∈ C →
        4 * q + 4 ≤ (C ∩ pieceBlock α).sum wtNode ∧
        ((C ∩ pieceBlock α).sum wtNode = 4 * q + 4 ↔
          (VNode.onS α ∉ C ∧ VNode.onSc α ∉ C ∧ ∀ t : Fin q, VNode.swU α t ∈ C ∧ VNode.swV α t ∈ C))) := by
    intro C hC α
    have he1 : VNode.offS α ∈ C ∨ VNode.onSc α ∈ C :=
      hC _ _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨α, Or.inl ⟨rfl, rfl⟩⟩))))
    have he2 : VNode.offSc α ∈ C ∨ VNode.onS α ∈ C :=
      hC _ _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨α, Or.inr ⟨rfl, rfl⟩⟩))))
    have hsw_edge : ∀ t : Fin q, VNode.swU α t ∈ C ∨ VNode.swV α t ∈ C := fun t =>
      hC _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨α, t, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩)))))
    have honSc_swU : ∀ t : Fin q, VNode.onSc α ∈ C ∨ VNode.swU α t ∈ C := fun t =>
      hC _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨α, t, Or.inl ⟨rfl, rfl⟩⟩)))))
    have honS_swV : ∀ t : Fin q, VNode.onS α ∈ C ∨ VNode.swV α t ∈ C := fun t =>
      hC _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨α, t, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)))))
    let swSum := ∑ t : Fin q, ((if VNode.swU α t ∈ C then 1 else 0) + (if VNode.swV α t ∈ C then 1 else 0))
    have hsw_ge_q : q ≤ swSum := by
      have hterm : ∀ t : Fin q, 1 ≤ (if VNode.swU α t ∈ C then 1 else 0) + (if VNode.swV α t ∈ C then 1 else 0) := by
        intro t; rcases hsw_edge t with h | h <;> simp [h]
      calc q = ∑ _t : Fin q, 1 := by simp
        _ ≤ swSum := Finset.sum_le_sum (fun t _ => hterm t)
    have hsw_eq_q : swSum = q ↔ ∀ t : Fin q,
        (VNode.swU α t ∈ C ∧ VNode.swV α t ∉ C) ∨ (VNode.swU α t ∉ C ∧ VNode.swV α t ∈ C) := by
      have hterm : ∀ t : Fin q, 1 ≤ (if VNode.swU α t ∈ C then 1 else 0) + (if VNode.swV α t ∈ C then 1 else 0) := by
        intro t; rcases hsw_edge t with h | h <;> simp [h]
      constructor
      · intro hEq t
        have h1 : (if VNode.swU α t ∈ C then 1 else 0) + (if VNode.swV α t ∈ C then 1 else 0) = 1 := by
          by_contra hne
          have hge2 : 2 ≤ (if VNode.swU α t ∈ C then 1 else 0) + (if VNode.swV α t ∈ C then 1 else 0) := by
            have := hterm t; omega
          have hlt : q < swSum := by
            calc q = ∑ _t' : Fin q, 1 := by simp
              _ < swSum := Finset.sum_lt_sum (fun t' _ => hterm t') ⟨t, Finset.mem_univ t, by omega⟩
          omega
        by_cases hu : VNode.swU α t ∈ C <;> by_cases hv : VNode.swV α t ∈ C <;> simp [hu, hv] at h1 ⊢
      · intro hall
        calc swSum = ∑ _t : Fin q, 1 := Finset.sum_congr rfl (fun t _ => by
              rcases hall t with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2])
          _ = q := by simp
    have hsw_2q : VNode.onS α ∉ C → VNode.onSc α ∉ C → swSum = 2 * q := by
      intro hns hnsc
      have hall : ∀ t : Fin q, VNode.swU α t ∈ C ∧ VNode.swV α t ∈ C := fun t =>
        ⟨(honSc_swU t).resolve_left hnsc, (honS_swV t).resolve_left hns⟩
      calc swSum = ∑ _t : Fin q, 2 := Finset.sum_congr rfl (fun t _ => by simp [(hall t).1, (hall t).2])
        _ = 2 * q := by simp [mul_comm]
    rw [hpiece_sum C α]
    change (3 * q + 2 ≤ _ + swSum) ∧ (_ + swSum = 3 * q + 2 ↔ _) ∧ _
    refine ⟨?_, ?_, ?_⟩
    · by_cases hf1 : VNode.offS α ∈ C <;> by_cases hf2 : VNode.offSc α ∈ C <;>
        by_cases hn1 : VNode.onS α ∈ C <;> by_cases hn2 : VNode.onSc α ∈ C <;>
        simp [hf1, hf2, hn1, hn2] at he1 he2 ⊢
      · omega
      · omega
      · omega
      · have := hsw_2q hn1 hn2; omega
      · omega
      · omega
      · omega
      · omega
      · omega
    · constructor
      · intro hEq
        by_cases hf1 : VNode.offS α ∈ C <;> by_cases hf2 : VNode.offSc α ∈ C <;>
          by_cases hn1 : VNode.onS α ∈ C <;> by_cases hn2 : VNode.onSc α ∈ C <;>
          simp [hf1, hf2, hn1, hn2] at he1 he2 hEq ⊢
        · omega
        · omega
        · omega
        · have := hsw_2q hn1 hn2; omega
        · omega
        · omega
        · omega
        · omega
        · exact hsw_eq_q.mp (by omega)
      · rintro ⟨hf1, hf2, hn1, hn2, hsw⟩
        simp [hf1, hf2, hn1, hn2, hsw_eq_q.mpr hsw]; omega
    · intro hf1 hf2
      refine ⟨?_, ?_⟩
      · by_cases hn1 : VNode.onS α ∈ C <;> by_cases hn2 : VNode.onSc α ∈ C <;>
          simp [hf1, hf2, hn1, hn2]
        · omega
        · omega
        · omega
        · have := hsw_2q hn1 hn2; omega
      · constructor
        · intro hEq
          by_cases hn1 : VNode.onS α ∈ C <;> by_cases hn2 : VNode.onSc α ∈ C <;>
            simp [hf1, hf2, hn1, hn2] at hEq ⊢
          · omega
          · omega
          · omega
          · intro t
            exact ⟨(honSc_swU t).resolve_left hn2, (honS_swV t).resolve_left hn1⟩
        · rintro ⟨hn1, hn2, hall⟩
          have h2q := hsw_2q hn1 hn2
          dsimp only [swSum] at h2q
          simp [hf1, hf2, hn1, hn2, h2q]; omega

  have hglobal_lb : ∀ C : Finset (VNode n d q), covN C → OPT ≤ C.sum wtNode := by
    intro C hC
    rw [hsum_decomp C]
    have hport_sum : Fintype.card (Port n) ≤ ∑ z : Port n, (C ∩ portBlock z).sum wtNode := by
      calc Fintype.card (Port n) = ∑ _z : Port n, 1 := by simp
        _ ≤ ∑ z : Port n, (C ∩ portBlock z).sum wtNode :=
            Finset.sum_le_sum (fun z _ => (hport_lb C hC z).1)
    by_cases hclean : ∀ i : Fin d, (C ∩ selBlock i).sum wtNode = 2 * Wsel
    · have hsel_sum : (∑ i : Fin d, (C ∩ selBlock i).sum wtNode) = 2 * d * Wsel := by
        rw [Finset.sum_congr rfl (fun i _ => hclean i), Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, smul_eq_mul]; ring
      let αC : Fin d → Bool := fun i => decide (VNode.sel i ∈ C)
      have hαC_spec : ∀ i : Fin d,
          (αC i = true → VNode.sel i ∈ C ∧ VNode.negS i ∉ C ∧ VNode.negSc i ∉ C) ∧
          (αC i = false → VNode.sel i ∉ C ∧ VNode.negS i ∈ C ∧ VNode.negSc i ∈ C) := by
        intro i
        rcases (hsel_lb C hC i).2.mp (hclean i) with h | h
        · exact ⟨fun _ => h, fun hf => by simp [αC, h.1] at hf⟩
        · exact ⟨fun ht => by simp [αC, h.1] at ht, fun _ => h⟩
      have hinact : ∀ α : Fin d → Bool, α ≠ αC →
          VNode.offS α ∈ C ∧ VNode.offSc α ∈ C := by
        intro α hne
        have hex : ∃ i : Fin d, α i ≠ αC i := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        obtain ⟨i, hi⟩ := hex
        cases hαi : α i
        · have hCi : αC i = true := by
            cases hc : αC i
            · exact (hi (hαi.trans hc.symm)).elim
            · rfl
          have hnotS := (hαC_spec i).1 hCi
          exact ⟨(hC _ _ (Or.inr (Or.inr (Or.inl ⟨α, i, Or.inr ⟨hαi, Or.inl ⟨rfl, rfl⟩⟩⟩)))).resolve_left hnotS.2.2,
                 (hC _ _ (Or.inr (Or.inr (Or.inl ⟨α, i, Or.inr ⟨hαi, Or.inr ⟨rfl, rfl⟩⟩⟩)))).resolve_left hnotS.2.1⟩
        · have hCi : αC i = false := by
            cases hc : αC i
            · rfl
            · exact (hi (hαi.trans hc.symm)).elim
          have hnotSel := (hαC_spec i).2 hCi
          exact ⟨(hC _ _ (Or.inr (Or.inr (Or.inl ⟨α, i, Or.inl ⟨hαi, rfl, Or.inl rfl⟩⟩)))).resolve_left hnotSel.1,
                 (hC _ _ (Or.inr (Or.inr (Or.inl ⟨α, i, Or.inl ⟨hαi, rfl, Or.inr rfl⟩⟩)))).resolve_left hnotSel.1⟩
      have hpiece_tot : (2 ^ d - 1) * (4 * q + 4) + (3 * q + 2) ≤
          ∑ α : Fin d → Bool, (C ∩ pieceBlock α).sum wtNode := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ αC)]
        have h1 := (hpiece_lb C hC αC).1
        have h2 : (2 ^ d - 1) * (4 * q + 4) ≤
            ∑ α ∈ Finset.univ.erase αC, (C ∩ pieceBlock α).sum wtNode := by
          have hcard : (Finset.univ.erase αC).card = 2 ^ d - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
            simp
          calc (2 ^ d - 1) * (4 * q + 4)
              = ∑ _α ∈ Finset.univ.erase αC, (4 * q + 4) := by rw [Finset.sum_const, hcard, smul_eq_mul]
            _ ≤ ∑ α ∈ Finset.univ.erase αC, (C ∩ pieceBlock α).sum wtNode := by
                apply Finset.sum_le_sum
                intro α hα
                have hne : α ≠ αC := (Finset.mem_erase.mp hα).1
                have hoff := hinact α hne
                exact ((hpiece_lb C hC α).2.2 hoff.1 hoff.2).1
        omega
      rw [hsel_sum]
      dsimp only [OPT]
      omega
    ·
      push Not at hclean
      obtain ⟨i0, hi0⟩ := hclean
      have hi0_ge : 3 * Wsel ≤ (C ∩ selBlock i0).sum wtNode := by
        have hlb := (hsel_lb C hC i0).1
        have h1 : VNode.sel i0 ∈ C ∨ VNode.negS i0 ∈ C := hC _ _ (Or.inl ⟨i0, rfl, Or.inl rfl⟩)
        have h2 : VNode.sel i0 ∈ C ∨ VNode.negSc i0 ∈ C := hC _ _ (Or.inl ⟨i0, rfl, Or.inr rfl⟩)
        have hsum : (C ∩ selBlock i0).sum wtNode =
            (if VNode.sel i0 ∈ C then 2 * Wsel else 0) +
            (if VNode.negS i0 ∈ C then Wsel else 0) +
            (if VNode.negSc i0 ∈ C then Wsel else 0) := by
          have hne1 : (VNode.sel i0 : VNode n d q) ∉ ({VNode.negS i0, VNode.negSc i0} : Finset _) := by simp
          have hne2 : (VNode.negS i0 : VNode n d q) ∉ ({VNode.negSc i0} : Finset _) := by simp
          have hfilt : (C ∩ selBlock i0) = (selBlock i0).filter (· ∈ C) := by ext v; simp [and_comm]
          rw [hfilt, Finset.sum_filter]
          simp only [selBlock, Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_singleton, wtNode]
          ring
        rw [hsum] at hi0 ⊢
        by_cases hs : VNode.sel i0 ∈ C <;> by_cases hns : VNode.negS i0 ∈ C <;> by_cases hnsc : VNode.negSc i0 ∈ C <;>
          simp [hs, hns, hnsc] at h1 h2 hi0 ⊢ <;> omega
      have hsel_sum : 2 * d * Wsel + Wsel ≤ ∑ i : Fin d, (C ∩ selBlock i).sum wtNode := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
        have hrest : (d - 1) * (2 * Wsel) ≤ ∑ i ∈ Finset.univ.erase i0, (C ∩ selBlock i).sum wtNode := by
          have hcard : (Finset.univ.erase i0).card = d - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          calc (d - 1) * (2 * Wsel)
              = ∑ _i ∈ Finset.univ.erase i0, 2 * Wsel := by rw [Finset.sum_const, hcard, smul_eq_mul]
            _ ≤ ∑ i ∈ Finset.univ.erase i0, (C ∩ selBlock i).sum wtNode :=
                Finset.sum_le_sum (fun i _ => (hsel_lb C hC i).1)
        have hdpos : 1 ≤ d := Fin.pos i0
        have : 2 * d * Wsel = (d - 1) * (2 * Wsel) + 2 * Wsel := by
          cases d with | zero => omega | succ d' => simp; ring
        omega
      have hpiece_sum_lb : 2 ^ d * (3 * q + 2) ≤ ∑ α : Fin d → Bool, (C ∩ pieceBlock α).sum wtNode := by
        calc 2 ^ d * (3 * q + 2)
            = ∑ _α : Fin d → Bool, (3 * q + 2) := by simp [smul_eq_mul]
          _ ≤ ∑ α : Fin d → Bool, (C ∩ pieceBlock α).sum wtNode :=
              Finset.sum_le_sum (fun α _ => (hpiece_lb C hC α).1)
      have hWbig : (2 ^ d - 1) * (4 * q + 4) + (3 * q + 2) ≤ Wsel + 2 ^ d * (3 * q + 2) := by
        have h2d : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by omega)
        dsimp only [Wsel]
        have : (2 ^ d - 1) * (4 * q + 4) + (3 * q + 2) + (q + 2) = 2 ^ d * (4 * q + 4) := by
          have h1 : (2 ^ d - 1) + 1 = 2 ^ d := Nat.sub_add_cancel h2d
          calc (2 ^ d - 1) * (4 * q + 4) + (3 * q + 2) + (q + 2)
              = (2 ^ d - 1) * (4 * q + 4) + 1 * (4 * q + 4) := by ring
            _ = ((2 ^ d - 1) + 1) * (4 * q + 4) := by rw [← add_mul]
            _ = 2 ^ d * (4 * q + 4) := by rw [h1]
        have h2 : 2 ^ d * (4 * q + 4) = 2 ^ d * (q + 2) + 2 ^ d * (3 * q + 2) := by ring
        omega
      dsimp only [OPT]
      omega

  let canCov (α : Fin d → Bool) (y : Fin q → Bool) : Finset (VNode n d q) :=
    let X := permPortSet ((P α).eval y)
    Finset.univ.filter fun v =>
      match v with
      | .sel i => α i = true
      | .negS i => α i = false
      | .negSc i => α i = false
      | .port z => z ∈ X
      | .portBar z => z ∉ X
      | .offS α' => α' ≠ α
      | .offSc α' => α' ≠ α
      | .onS α' => α' = α
      | .onSc α' => α' = α
      | .swU α' t => α' ≠ α ∨ y t = false
      | .swV α' t => α' ≠ α ∨ y t = true
  have hcan_ok : ∀ (α : Fin d → Bool) (y : Fin q → Bool),
      covN (canCov α y) ∧ (canCov α y).sum wtNode = OPT ∧
      ∀ z : Port n, (z ∈ permPortSet ((P α).eval y) ↔ VNode.port z ∈ canCov α y) := by
    intro α y
    let C := canCov α y
    let X := permPortSet ((P α).eval y)
    refine ⟨?_, ?_, fun z => by simp [C, canCov, X]⟩
    · intro u v huv
      rcases huv with
        ⟨i, rfl, rfl | rfl⟩ |
        ⟨z, rfl, rfl⟩ |
        ⟨α', i, ⟨hαi, rfl, rfl | rfl⟩ | ⟨hαi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩⟩ |
        ⟨α', ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
        ⟨α', t, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
        ⟨α', z, ⟨hz1, ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩⟩ | ⟨hz0, ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩⟩⟩ |
        ⟨α', t, z, ⟨hz0, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨hz1, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩⟩
      · cases h : α i <;> simp [C, canCov, h]
      · cases h : α i <;> simp [C, canCov, h]
      · by_cases hz : z ∈ X <;> simp [C, canCov, X, hz]
      · by_cases heq : α' = α
        · subst heq; simp [C, canCov, hαi]
        · simp [C, canCov, heq]
      · by_cases heq : α' = α
        · subst heq; simp [C, canCov, hαi]
        · simp [C, canCov, heq]
      · by_cases heq : α' = α
        · subst heq; simp [C, canCov, hαi]
        · simp [C, canCov, heq]
      · by_cases heq : α' = α
        · subst heq; simp [C, canCov, hαi]
        · simp [C, canCov, heq]
      · by_cases heq : α' = α <;> simp [C, canCov, heq]
      · by_cases heq : α' = α <;> simp [C, canCov, heq]
      · by_cases heq : α' = α <;> simp [C, canCov, heq]
      · by_cases heq : α' = α <;> simp [C, canCov, heq]
      · by_cases heq : α' = α
        · subst heq; cases hy : y t <;> simp [C, canCov, hy]
        · simp [C, canCov, heq]
      · by_cases heq : α' = α
        · subst α'; right; simp only [C, canCov, X, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ((P α).eval_spec y z).1.mpr (Or.inl hz1)
        · left; simp [C, canCov, heq]
      · by_cases heq : α' = α
        · subst α'; right; simp only [C, canCov, X, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ((P α).eval_spec y z).1.mpr (Or.inl hz1)
        · left; simp [C, canCov, heq]
      · by_cases heq : α' = α
        · subst α'; right; simp only [C, canCov, X, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ((P α).eval_spec y z).2.mpr (Or.inl hz0)
        · left; simp [C, canCov, heq]
      · by_cases heq : α' = α
        · subst α'; right; simp only [C, canCov, X, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ((P α).eval_spec y z).2.mpr (Or.inl hz0)
        · left; simp [C, canCov, heq]
      · by_cases heq : α' = α
        · subst α'
          cases hy : y t
          · right; simp only [C, canCov, X, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ((P α).eval_spec y z).1.mpr (Or.inr ⟨t, Or.inl ⟨hy, hz0⟩⟩)
          · left; simp [C, canCov, hy]
        · left; simp [C, canCov, heq]
      · by_cases heq : α' = α
        · subst α'
          cases hy : y t
          · left; simp [C, canCov, hy]
          · right; simp only [C, canCov, X, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ((P α).eval_spec y z).2.mpr (Or.inr ⟨t, Or.inl ⟨hy, hz0⟩⟩)
        · left; simp [C, canCov, heq]
      · by_cases heq : α' = α
        · subst α'
          cases hy : y t
          · left; simp [C, canCov, hy]
          · right; simp only [C, canCov, X, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ((P α).eval_spec y z).1.mpr (Or.inr ⟨t, Or.inr ⟨hy, hz1⟩⟩)
        · left; simp [C, canCov, heq]
      · by_cases heq : α' = α
        · subst α'
          cases hy : y t
          · right; simp only [C, canCov, X, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ((P α).eval_spec y z).2.mpr (Or.inr ⟨t, Or.inr ⟨hy, hz1⟩⟩)
          · left; simp [C, canCov, hy]
        · left; simp [C, canCov, heq]
    · rw [hsum_decomp C]
      have hs1 : (∑ i : Fin d, (C ∩ selBlock i).sum wtNode) = 2 * d * Wsel := by
        have hterm : ∀ i : Fin d, (C ∩ selBlock i).sum wtNode = 2 * Wsel := by
          intro i
          have hne1 : (VNode.sel i : VNode n d q) ∉ ({VNode.negS i, VNode.negSc i} : Finset _) := by simp
          have hne2 : (VNode.negS i : VNode n d q) ∉ ({VNode.negSc i} : Finset _) := by simp
          have hfilt : (C ∩ selBlock i) = (selBlock i).filter (· ∈ C) := by ext v; simp [and_comm]
          rw [hfilt, Finset.sum_filter]
          simp only [selBlock, Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_singleton, wtNode]
          cases h : α i <;> simp [C, canCov, h] <;> omega
        rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, smul_eq_mul]; ring
      have hs2 : (∑ z : Port n, (C ∩ portBlock z).sum wtNode) = Fintype.card (Port n) := by
        have hterm : ∀ z : Port n, (C ∩ portBlock z).sum wtNode = 1 := by
          intro z
          have hfilt : (C ∩ portBlock z) = (portBlock z).filter (· ∈ C) := by ext v; simp [and_comm]
          have hne : (VNode.port z : VNode n d q) ≠ VNode.portBar z := by intro h; cases h
          rw [hfilt, Finset.sum_filter]
          by_cases hz : z ∈ X <;> simp [portBlock, Finset.sum_pair hne, wtNode, C, canCov, X, hz]
        rw [Finset.sum_congr rfl (fun z _ => hterm z), Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
      have hs3 : (∑ α' : Fin d → Bool, (C ∩ pieceBlock α').sum wtNode) =
          (2 ^ d - 1) * (4 * q + 4) + (3 * q + 2) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ α)]
        have hact : (C ∩ pieceBlock α).sum wtNode = 3 * q + 2 := by
          rw [hpiece_sum C α]
          have hsw : (∑ t : Fin q, ((if VNode.swU α t ∈ C then 1 else 0) + (if VNode.swV α t ∈ C then 1 else 0))) = q := by
            calc _ = ∑ _t : Fin q, 1 := Finset.sum_congr rfl (fun t _ => by
                  cases hy : y t <;> simp [C, canCov, hy])
              _ = q := by simp
          rw [hsw]
          simp [C, canCov]; omega
        have hinact : ∀ α' ∈ Finset.univ.erase α, (C ∩ pieceBlock α').sum wtNode = 4 * q + 4 := by
          intro α' hα'
          have hne : α' ≠ α := (Finset.mem_erase.mp hα').1
          rw [hpiece_sum C α']
          have hsw : (∑ t : Fin q, ((if VNode.swU α' t ∈ C then 1 else 0) + (if VNode.swV α' t ∈ C then 1 else 0))) = 2 * q := by
            calc _ = ∑ _t : Fin q, 2 := Finset.sum_congr rfl (fun t _ => by simp [C, canCov, hne])
              _ = 2 * q := by simp [mul_comm]
          rw [hsw]
          simp [C, canCov, hne]; omega
        have hcard : (Finset.univ.erase α).card = 2 ^ d - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; simp
        rw [hact, Finset.sum_congr rfl hinact, Finset.sum_const, hcard, smul_eq_mul, add_comm]
      rw [hs1, hs2, hs3]
      dsimp only [OPT]; ring

  have hopt_legal : ∀ C : Finset (VNode n d q), covN C → C.sum wtNode = OPT →
      ∃ σ : Equiv.Perm (Fin n), ∀ z : Port n, (z ∈ permPortSet σ ↔ VNode.port z ∈ C) := by
    intro C hC hsumOPT

    have hclean : ∀ i : Fin d, (C ∩ selBlock i).sum wtNode = 2 * Wsel := by
      by_contra hnot
      push Not at hnot
      obtain ⟨i0, hi0⟩ := hnot
      have hi0_ge : 3 * Wsel ≤ (C ∩ selBlock i0).sum wtNode := by
        have h1 : VNode.sel i0 ∈ C ∨ VNode.negS i0 ∈ C := hC _ _ (Or.inl ⟨i0, rfl, Or.inl rfl⟩)
        have h2 : VNode.sel i0 ∈ C ∨ VNode.negSc i0 ∈ C := hC _ _ (Or.inl ⟨i0, rfl, Or.inr rfl⟩)
        have hsum : (C ∩ selBlock i0).sum wtNode =
            (if VNode.sel i0 ∈ C then 2 * Wsel else 0) +
            (if VNode.negS i0 ∈ C then Wsel else 0) +
            (if VNode.negSc i0 ∈ C then Wsel else 0) := by
          have hne1 : (VNode.sel i0 : VNode n d q) ∉ ({VNode.negS i0, VNode.negSc i0} : Finset _) := by simp
          have hne2 : (VNode.negS i0 : VNode n d q) ∉ ({VNode.negSc i0} : Finset _) := by simp
          have hfilt : (C ∩ selBlock i0) = (selBlock i0).filter (· ∈ C) := by ext v; simp [and_comm]
          rw [hfilt, Finset.sum_filter]
          simp only [selBlock, Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_singleton, wtNode]
          ring
        rw [hsum] at hi0 ⊢
        by_cases hs : VNode.sel i0 ∈ C <;> by_cases hns : VNode.negS i0 ∈ C <;> by_cases hnsc : VNode.negSc i0 ∈ C <;>
          simp [hs, hns, hnsc] at h1 h2 hi0 ⊢ <;> omega
      have hsel_sum : 2 * d * Wsel + Wsel ≤ ∑ i : Fin d, (C ∩ selBlock i).sum wtNode := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
        have hrest : (d - 1) * (2 * Wsel) ≤ ∑ i ∈ Finset.univ.erase i0, (C ∩ selBlock i).sum wtNode := by
          have hcard : (Finset.univ.erase i0).card = d - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          calc (d - 1) * (2 * Wsel)
              = ∑ _i ∈ Finset.univ.erase i0, 2 * Wsel := by rw [Finset.sum_const, hcard, smul_eq_mul]
            _ ≤ ∑ i ∈ Finset.univ.erase i0, (C ∩ selBlock i).sum wtNode :=
                Finset.sum_le_sum (fun i _ => (hsel_lb C hC i).1)
        have hdpos : 1 ≤ d := Fin.pos i0
        have : 2 * d * Wsel = (d - 1) * (2 * Wsel) + 2 * Wsel := by
          cases d with | zero => omega | succ d' => simp; ring
        omega
      have hport_sum : Fintype.card (Port n) ≤ ∑ z : Port n, (C ∩ portBlock z).sum wtNode := by
        calc Fintype.card (Port n) = ∑ _z : Port n, 1 := by simp
          _ ≤ ∑ z : Port n, (C ∩ portBlock z).sum wtNode :=
              Finset.sum_le_sum (fun z _ => (hport_lb C hC z).1)
      have hpiece_sum_lb : 2 ^ d * (3 * q + 2) ≤ ∑ α : Fin d → Bool, (C ∩ pieceBlock α).sum wtNode := by
        calc 2 ^ d * (3 * q + 2) = ∑ _α : Fin d → Bool, (3 * q + 2) := by simp [smul_eq_mul]
          _ ≤ ∑ α : Fin d → Bool, (C ∩ pieceBlock α).sum wtNode :=
              Finset.sum_le_sum (fun α _ => (hpiece_lb C hC α).1)
      have hWstrict : (2 ^ d - 1) * (4 * q + 4) + (3 * q + 2) < Wsel + 2 ^ d * (3 * q + 2) := by
        have h2d : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by omega)
        dsimp only [Wsel]
        have : (2 ^ d - 1) * (4 * q + 4) + (3 * q + 2) + (q + 2) = 2 ^ d * (4 * q + 4) := by
          have h1 : (2 ^ d - 1) + 1 = 2 ^ d := Nat.sub_add_cancel h2d
          calc (2 ^ d - 1) * (4 * q + 4) + (3 * q + 2) + (q + 2)
              = (2 ^ d - 1) * (4 * q + 4) + 1 * (4 * q + 4) := by ring
            _ = ((2 ^ d - 1) + 1) * (4 * q + 4) := by rw [← add_mul]
            _ = 2 ^ d * (4 * q + 4) := by rw [h1]
        have h2 : 2 ^ d * (4 * q + 4) = 2 ^ d * (q + 2) + 2 ^ d * (3 * q + 2) := by ring
        omega
      rw [hsum_decomp C] at hsumOPT
      dsimp only [OPT] at hsumOPT
      omega
    let αC : Fin d → Bool := fun i => decide (VNode.sel i ∈ C)
    have hαC_spec : ∀ i : Fin d,
        (αC i = true → VNode.sel i ∈ C ∧ VNode.negS i ∉ C ∧ VNode.negSc i ∉ C) ∧
        (αC i = false → VNode.sel i ∉ C ∧ VNode.negS i ∈ C ∧ VNode.negSc i ∈ C) := by
      intro i
      rcases (hsel_lb C hC i).2.mp (hclean i) with h | h
      · exact ⟨fun _ => h, fun hf => by simp [αC, h.1] at hf⟩
      · exact ⟨fun ht => by simp [αC, h.1] at ht, fun _ => h⟩
    have hinact : ∀ α : Fin d → Bool, α ≠ αC → VNode.offS α ∈ C ∧ VNode.offSc α ∈ C := by
      intro α hne
      have hex : ∃ i : Fin d, α i ≠ αC i := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨i, hi⟩ := hex
      cases hαi : α i
      · have hCi : αC i = true := by
          cases hc : αC i
          · exact (hi (hαi.trans hc.symm)).elim
          · rfl
        have hnotS := (hαC_spec i).1 hCi
        exact ⟨(hC _ _ (Or.inr (Or.inr (Or.inl ⟨α, i, Or.inr ⟨hαi, Or.inl ⟨rfl, rfl⟩⟩⟩)))).resolve_left hnotS.2.2,
               (hC _ _ (Or.inr (Or.inr (Or.inl ⟨α, i, Or.inr ⟨hαi, Or.inr ⟨rfl, rfl⟩⟩⟩)))).resolve_left hnotS.2.1⟩
      · have hCi : αC i = false := by
          cases hc : αC i
          · rfl
          · exact (hi (hαi.trans hc.symm)).elim
        have hnotSel := (hαC_spec i).2 hCi
        exact ⟨(hC _ _ (Or.inr (Or.inr (Or.inl ⟨α, i, Or.inl ⟨hαi, rfl, Or.inl rfl⟩⟩)))).resolve_left hnotSel.1,
               (hC _ _ (Or.inr (Or.inr (Or.inl ⟨α, i, Or.inl ⟨hαi, rfl, Or.inr rfl⟩⟩)))).resolve_left hnotSel.1⟩

    have hsel_sum : (∑ i : Fin d, (C ∩ selBlock i).sum wtNode) = 2 * d * Wsel := by
      rw [Finset.sum_congr rfl (fun i _ => hclean i), Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul]; ring
    have hport_lb_sum : Fintype.card (Port n) ≤ ∑ z : Port n, (C ∩ portBlock z).sum wtNode := by
      calc Fintype.card (Port n) = ∑ _z : Port n, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum (fun z _ => (hport_lb C hC z).1)
    have hinact_sum : (2 ^ d - 1) * (4 * q + 4) ≤
        ∑ α ∈ Finset.univ.erase αC, (C ∩ pieceBlock α).sum wtNode := by
      have hcard : (Finset.univ.erase αC).card = 2 ^ d - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; simp
      calc (2 ^ d - 1) * (4 * q + 4)
          = ∑ _α ∈ Finset.univ.erase αC, (4 * q + 4) := by rw [Finset.sum_const, hcard, smul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum (fun α hα =>
            ((hpiece_lb C hC α).2.2 (hinact α (Finset.mem_erase.mp hα).1).1
              (hinact α (Finset.mem_erase.mp hα).1).2).1)
    have hact_lb := (hpiece_lb C hC αC).1
    rw [hsum_decomp C, hsel_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ αC)] at hsumOPT
    have hport_exact : (∑ z : Port n, (C ∩ portBlock z).sum wtNode) = Fintype.card (Port n) := by
      dsimp only [OPT] at hsumOPT; omega
    have hact_exact : (C ∩ pieceBlock αC).sum wtNode = 3 * q + 2 := by
      dsimp only [OPT] at hsumOPT; omega
    have hport_bar : ∀ z : Port n, VNode.portBar z ∈ C ↔ VNode.port z ∉ C := by
      intro z
      refine (hport_lb C hC z).2.mp ?_
      by_contra hne
      have hge2 : 2 ≤ (C ∩ portBlock z).sum wtNode := by have := (hport_lb C hC z).1; omega
      have hlt : Fintype.card (Port n) < ∑ z' : Port n, (C ∩ portBlock z').sum wtNode := by
        calc Fintype.card (Port n) = ∑ _z' : Port n, 1 := by simp
          _ < _ := Finset.sum_lt_sum (fun z' _ => (hport_lb C hC z').1) ⟨z, Finset.mem_univ z, by omega⟩
      omega
    obtain ⟨hoffS, hoffSc, _, _, hsw_act⟩ := (hpiece_lb C hC αC).2.1.mp hact_exact
    let yC : Fin q → Bool := fun t => decide (VNode.swV αC t ∈ C)
    have hyC_spec : ∀ t : Fin q,
        (yC t = false → VNode.swU αC t ∈ C ∧ VNode.swV αC t ∉ C) ∧
        (yC t = true → VNode.swU αC t ∉ C ∧ VNode.swV αC t ∈ C) := by
      intro t
      rcases hsw_act t with h | h
      · exact ⟨fun _ => h, fun ht => by simp [yC, h.2] at ht⟩
      · exact ⟨fun hf => by simp [yC, h.2] at hf, fun _ => h⟩
    refine ⟨(P αC).eval yC, fun z => ?_⟩
    constructor
    · intro hz
      rcases ((P αC).eval_spec yC z).1.mp hz with hz1 | ⟨t, ⟨hy, hz0⟩ | ⟨hy, hz1⟩⟩
      · cases hS : isPortS n z
        · exact (hC _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨αC, z, Or.inl ⟨hz1, Or.inr ⟨hS, rfl, rfl⟩⟩⟩))))))).resolve_left hoffS
        · exact (hC _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨αC, z, Or.inl ⟨hz1, Or.inl ⟨hS, rfl, rfl⟩⟩⟩))))))).resolve_left hoffSc
      · have hnotV := ((hyC_spec t).1 hy).2
        exact (hC _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨αC, t, z, Or.inl ⟨hz0, Or.inl ⟨rfl, rfl⟩⟩⟩))))))).resolve_left hnotV
      · have hnotU := ((hyC_spec t).2 hy).1
        exact (hC _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨αC, t, z, Or.inr ⟨hz1, Or.inl ⟨rfl, rfl⟩⟩⟩))))))).resolve_left hnotU
    · intro hzC
      by_contra hnot
      have hbar : VNode.portBar z ∈ C := by
        rcases ((P αC).eval_spec yC z).2.mp hnot with hz0 | ⟨t, ⟨hy, hz0⟩ | ⟨hy, hz1⟩⟩
        · cases hS : isPortS n z
          · exact (hC _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨αC, z, Or.inr ⟨hz0, Or.inr ⟨hS, rfl, rfl⟩⟩⟩))))))).resolve_left hoffSc
          · exact (hC _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨αC, z, Or.inr ⟨hz0, Or.inl ⟨hS, rfl, rfl⟩⟩⟩))))))).resolve_left hoffS
        · have hnotU := ((hyC_spec t).2 hy).1
          exact (hC _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨αC, t, z, Or.inl ⟨hz0, Or.inr ⟨rfl, rfl⟩⟩⟩))))))).resolve_left hnotU
        · have hnotV := ((hyC_spec t).1 hy).2
          exact (hC _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨αC, t, z, Or.inr ⟨hz1, Or.inr ⟨rfl, rfl⟩⟩⟩))))))).resolve_left hnotV
      exact (hport_bar z).mp hbar hzC

  let N := Fintype.card (VNode n d q)
  let eV : VNode n d q ≃ Fin N := Fintype.equivFin (VNode n d q)
  let G : Finset (Fin N × Fin N) :=
    Finset.univ.filter fun e => e.1 < e.2 ∧ (dirEdge (eV.symm e.1) (eV.symm e.2) ∨ dirEdge (eV.symm e.2) (eV.symm e.1))
  let w : Fin N → ℕ := fun x => wtNode (eV.symm x)
  let p : Port n → Fin N := fun z => eV (.port z)
  let D : Finset (Fin N) := Finset.univ.filter fun x => isDNode (eV.symm x) = true
  let S : Finset (Fin N) := Finset.univ.filter fun x => isSNode (eV.symm x) = true
  have hcov_iff : ∀ C : Finset (Fin N),
      (∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ↔ covN (C.map eV.symm.toEmbedding) := by
    intro C
    constructor
    · intro h u v huv
      have hne : eV u ≠ eV v := fun heq => (hdir_bip u v huv).1 (eV.injective heq)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have he : (eV u, eV v) ∈ G := by
          simp only [G, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
          exact ⟨hlt, Or.inl huv⟩
        rcases h (eV u, eV v) he with h1 | h2
        · left; exact Finset.mem_map.mpr ⟨eV u, h1, Equiv.symm_apply_apply _ _⟩
        · right; exact Finset.mem_map.mpr ⟨eV v, h2, Equiv.symm_apply_apply _ _⟩
      · have he : (eV v, eV u) ∈ G := by
          simp only [G, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
          exact ⟨hgt, Or.inr huv⟩
        rcases h (eV v, eV u) he with h1 | h2
        · right; exact Finset.mem_map.mpr ⟨eV v, h1, Equiv.symm_apply_apply _ _⟩
        · left; exact Finset.mem_map.mpr ⟨eV u, h2, Equiv.symm_apply_apply _ _⟩
    · intro h e he
      obtain ⟨_, huv | hvu⟩ := (Finset.mem_filter.mp he).2
      · rcases h _ _ huv with h1 | h2
        · left; obtain ⟨x, hx, hxeq⟩ := Finset.mem_map.mp h1; rwa [← eV.symm.injective hxeq]
        · right; obtain ⟨x, hx, hxeq⟩ := Finset.mem_map.mp h2; rwa [← eV.symm.injective hxeq]
      · rcases h _ _ hvu with h1 | h2
        · right; obtain ⟨x, hx, hxeq⟩ := Finset.mem_map.mp h1; rwa [← eV.symm.injective hxeq]
        · left; obtain ⟨x, hx, hxeq⟩ := Finset.mem_map.mp h2; rwa [← eV.symm.injective hxeq]
  have hsum_map : ∀ C : Finset (Fin N), C.sum w = (C.map eV.symm.toEmbedding).sum wtNode := by
    intro C; rw [Finset.sum_map]; rfl
  refine ⟨N, G, w, p, D, S, ∅, ∅, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have hD_eq : D = Finset.univ.image (fun i : Fin d => eV (.sel i)) := by
      ext x
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hx
        cases h : eV.symm x <;> simp [isDNode, h] at hx
        rename_i i
        exact ⟨i, by rw [← h, Equiv.apply_symm_apply]⟩
      · rintro ⟨i, rfl⟩; simp [isDNode]
    rw [hD_eq, Finset.card_image_of_injective _ (fun i1 i2 h => by
      have := eV.injective h; cases this; rfl), Finset.card_univ, Fintype.card_fin]
  ·
    intro e he h1D h2D
    obtain ⟨_, huv | hvu⟩ := (Finset.mem_filter.mp he).2
    · have hd1 : isDNode (eV.symm e.1) = false := by
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at h1D; exact Bool.eq_false_iff.mpr h1D
      have hd2 : isDNode (eV.symm e.2) = false := by
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at h2D; exact Bool.eq_false_iff.mpr h2D
      have hne := (hdir_bip _ _ huv).2 hd1 hd2
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      cases h1 : isSNode (eV.symm e.1) <;> cases h2 : isSNode (eV.symm e.2)
      · exact absurd (h1.trans h2.symm) hne
      · simp
      · simp
      · exact absurd (h1.trans h2.symm) hne
    · have hd1 : isDNode (eV.symm e.1) = false := by
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at h1D; exact Bool.eq_false_iff.mpr h1D
      have hd2 : isDNode (eV.symm e.2) = false := by
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at h2D; exact Bool.eq_false_iff.mpr h2D
      have hne := (hdir_bip _ _ hvu).2 hd2 hd1
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      cases h1 : isSNode (eV.symm e.1) <;> cases h2 : isSNode (eV.symm e.2)
      · exact absurd (h2.trans h1.symm) hne
      · simp
      · simp
      · exact absurd (h2.trans h1.symm) hne
  ·
    refine ⟨∅, ∅, shoreU n, shoreU n, by simp, fun i _ j _ _ => ?_⟩
    simp [S, p, isSNode, isPortS]
  ·
    refine ⟨rfl, rfl, fun z1 z2 h => by have := eV.injective h; cases this; rfl,
      fun z => by simp [D, p, isDNode],
      fun v => by dsimp only [w]; cases eV.symm v <;> simp [wtNode] <;> positivity,
      fun e he => (Finset.mem_filter.mp he).2.1⟩
  ·
    intro X
    constructor
    · rintro ⟨σ, hσs, hσn⟩
      have hX_eq : X = permPortSet σ := by
        ext z
        cases z with
        | none => rw [hσn, mem_permPortSet_none]
        | some ij => rw [hσs ij.1 ij.2, mem_permPortSet_some]
      subst hX_eq
      obtain ⟨α, hσα⟩ := hPcov σ
      obtain ⟨y, _, hyσ⟩ := Finset.mem_image.mp hσα
      obtain ⟨hcov_can, hsum_can, hport_can⟩ := hcan_ok α y
      let C : Finset (Fin N) := (canCov α y).map eV.toEmbedding
      have hC_map : C.map eV.symm.toEmbedding = canCov α y := by
        ext v; simp [C]
      refine ⟨C, (hcov_iff C).mpr (by rwa [hC_map]), ?_, Finset.empty_subset _, Finset.disjoint_empty_left _, ?_⟩
      · intro B hB
        rw [hsum_map C, hsum_map B, hC_map, hsum_can]
        exact hglobal_lb _ ((hcov_iff B).mp hB)
      · intro z
        rw [← hyσ, hport_can z]
        simp [C, p]
    · rintro ⟨C, hcovC, hoptC, _, _, hportC⟩
      have hcov_can0 := (hcan_ok (fun _ => false) (fun _ => false)).1
      have hsum_can0 := (hcan_ok (fun _ => false) (fun _ => false)).2.1
      let B0 : Finset (Fin N) := (canCov (fun _ => false) (fun _ => false)).map eV.toEmbedding
      have hB0_map : B0.map eV.symm.toEmbedding = canCov (fun _ => false) (fun _ => false) := by
        ext v; simp [B0]
      have hle_OPT : (C.map eV.symm.toEmbedding).sum wtNode ≤ OPT := by
        have h1 := hoptC B0 ((hcov_iff B0).mpr (by rwa [hB0_map]))
        rw [hsum_map C, hsum_map B0, hB0_map, hsum_can0] at h1
        exact h1
      have hge_OPT : OPT ≤ (C.map eV.symm.toEmbedding).sum wtNode :=
        hglobal_lb _ ((hcov_iff C).mp hcovC)
      obtain ⟨σ, hσ⟩ := hopt_legal _ ((hcov_iff C).mp hcovC) (le_antisymm hle_OPT hge_OPT)
      refine ⟨σ, fun i j => ?_, ?_⟩
      · rw [hportC, ← mem_permPortSet_some σ i j, hσ]
        simp [p]
      · rw [hportC, ← mem_permPortSet_none σ, hσ]
        simp [p]

private lemma sign_eq_of_dec {α : Type*} [Fintype α] {d1 d2 : DecidableEq α} (σ : Equiv.Perm α) :
    @Equiv.Perm.sign α d1 _ σ = @Equiv.Perm.sign α d2 _ σ := by
  have : d1 = d2 := Subsingleton.elim d1 d2
  subst this; rfl

private lemma main_aux {n d s : ℕ} {instD : DecidableEq (Fin n)} :
    let V := Fin n
    let Port := Option (V × V)
    let legal := fun (X : Finset Port) =>
      ∃ σ : Equiv.Perm V, (∀ i j, some (i, j) ∈ X ↔ σ i = j) ∧
        (none ∈ X ↔ @Equiv.Perm.sign V instD _ σ = -1)
    let host := fun (t : ℕ) (strict : Bool) =>
      ∃ (N : ℕ) (G : Finset (Fin N × Fin N)) (w : Fin N → ℕ)
        (p : Port → Fin N) (D S I O : Finset (Fin N)),
        D.card ≤ d ∧ (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)) ∧
        (∃ R C U T : Finset V, R.card + C.card ≤ t ∧
          ∀ i, i ∉ R → ∀ j, j ∉ C → p (some (i, j)) ∉ D →
            (p (some (i, j)) ∈ S ↔ (i ∈ U ↔ j ∈ T))) ∧
        (strict = true → I = ∅ ∧ O = ∅ ∧ Function.Injective p ∧
          (∀ z, p z ∉ D) ∧ (∀ v, 0 < w v) ∧ ∀ e ∈ G, e.1 < e.2) ∧
        let cov := fun (C : Finset (Fin N)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
        let sel := fun (C : Finset (Fin N)) =>
          cov C ∧ (∀ B, cov B → C.sum w ≤ B.sum w) ∧ I ⊆ C ∧ Disjoint O C
        ∀ X : Finset Port, legal X ↔ ∃ C, sel C ∧ ∀ z, (z ∈ X ↔ p z ∈ C)
    (host s false → n.factorial ≤ 2 ^ (d + min ((n + 1) / 3) ((n + s + 2) / 4))) ∧
      (8 * (n + 1) * n.factorial ≤ 2 ^ (d + (n + 2) / 4) → host 0 true) := by
  constructor
  · rintro ⟨N, G, w, p, D, S, I, O, hD, hbip, hshores, _, hlegal⟩
    refine lower_bound_part1 n d s N G w p D S I O hD hbip hshores ?_
    intro X
    have hX := hlegal X
    constructor
    · rintro ⟨σ, hs, hn⟩
      obtain ⟨C, ⟨h1, h2, h3, h4⟩, h5⟩ := hX.mp ⟨σ, hs, by rwa [sign_eq_of_dec (d1 := instD) (d2 := instDecidableEqFin n) σ]⟩
      exact ⟨C, h1, h2, h3, h4, h5⟩
    · rintro ⟨C, h1, h2, h3, h4, h5⟩
      obtain ⟨σ, hs, hn⟩ := hX.mpr ⟨C, ⟨h1, h2, h3, h4⟩, h5⟩
      exact ⟨σ, hs, by rwa [← sign_eq_of_dec (d1 := instD) (d2 := instDecidableEqFin n) σ]⟩
  · intro hbound
    obtain ⟨N, G, w, p, D, S, I, O, hD, hbip, hshores, hstrict, hlegal⟩ := upper_bound_part2 n d hbound
    refine ⟨N, G, w, p, D, S, I, O, hD, hbip, hshores, fun _ => hstrict, ?_⟩
    dsimp only
    intro X
    have hX := hlegal X
    constructor
    · rintro ⟨σ, hs, hn⟩
      obtain ⟨C, h1, h2, h3, h4, h5⟩ := hX.mp ⟨σ, hs, by rwa [← sign_eq_of_dec (d1 := instD) (d2 := instDecidableEqFin n) σ]⟩
      exact ⟨C, ⟨h1, h2, h3, h4⟩, h5⟩
    · rintro ⟨C, ⟨h1, h2, h3, h4⟩, h5⟩
      obtain ⟨σ, hs, hn⟩ := hX.mpr ⟨C, h1, h2, h3, h4, h5⟩
      exact ⟨σ, hs, by rwa [sign_eq_of_dec (d1 := instD) (d2 := instDecidableEqFin n) σ]⟩

end PEqualNP.Outside.L_pcx_555

theorem PEqualNP.Outside.L_pcx_555 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ n d s : Nat,
  let V := Fin n
  let Port := Option (V × V)
  let legal := fun (X : Finset Port) =>
    ∃ σ : Equiv.Perm V, (∀ i j, some (i,j) ∈ X ↔ σ i = j) ∧
      (none ∈ X ↔ Equiv.Perm.sign σ = -1)
  let host := fun (t : Nat) (strict : Bool) =>
    ∃ (N : Nat) (G : Finset (Fin N × Fin N)) (w : Fin N → Nat)
      (p : Port → Fin N) (D S I O : Finset (Fin N)),
      D.card ≤ d ∧ (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)) ∧
      (∃ R C U T : Finset V, R.card + C.card ≤ t ∧
        ∀ i, i ∉ R → ∀ j, j ∉ C → p (some (i,j)) ∉ D →
          (p (some (i,j)) ∈ S ↔ (i ∈ U ↔ j ∈ T))) ∧
      (strict = true → I = ∅ ∧ O = ∅ ∧ Function.Injective p ∧
        (∀ z, p z ∉ D) ∧ (∀ v, 0 < w v) ∧ ∀ e ∈ G, e.1 < e.2) ∧
      let cov := fun (C : Finset (Fin N)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
      let sel := fun (C : Finset (Fin N)) =>
        cov C ∧ (∀ B, cov B → C.sum w ≤ B.sum w) ∧ I ⊆ C ∧ Disjoint O C
      ∀ X : Finset Port, legal X ↔ ∃ C, sel C ∧ ∀ z, (z ∈ X ↔ p z ∈ C)
  (host s false → n.factorial ≤ 2^(d + min ((n+1)/3) ((n+s+2)/4))) ∧
    (8*(n+1)*n.factorial ≤ 2^(d + (n+2)/4) → host 0 true)) := by
  intro n d s
  exact @PEqualNP.Outside.L_pcx_555.main_aux n d s _

import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_594_aux

section TwoAdic

def popcount (n : ℕ) : ℕ :=
  if h : n = 0 then 0 else n % 2 + popcount (n / 2)
termination_by n

lemma popcount_zero : popcount 0 = 0 := by rw [popcount]; rfl

lemma popcount_eq (n : ℕ) (hn : 0 < n) : popcount n = n % 2 + popcount (n / 2) := by
  rw [popcount]; simp [show n ≠ 0 by omega]

lemma popcount_pos (n : ℕ) (hn : 0 < n) : 0 < popcount n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [popcount_eq n hn]
    by_cases hodd : n % 2 = 1
    · omega
    · have hdiv : 0 < n / 2 := by omega
      have hlt : n / 2 < n := Nat.div_lt_self hn (by norm_num)
      have := ih (n / 2) hlt hdiv
      omega

lemma popcount_two_mul (m : ℕ) : popcount (2 * m) = popcount m := by
  cases m with
  | zero => simp [popcount_zero]
  | succ k =>
    rw [popcount_eq (2 * (k + 1)) (by omega)]
    simp

lemma popcount_two_mul_add_one (m : ℕ) : popcount (2 * m + 1) = 1 + popcount m := by
  rw [popcount_eq (2 * m + 1) (by omega)]
  have h1 : (2 * m + 1) % 2 = 1 := by omega
  have h2 : (2 * m + 1) / 2 = m := by omega
  rw [h1, h2]

lemma two_pow_popcount_le (n : ℕ) : 2 ^ popcount n ≤ n + 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [popcount_zero]
    | succ m =>
      rw [popcount_eq (m + 1) (by omega)]
      have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (by omega) (by norm_num)
      have hih := ih ((m + 1) / 2) hlt
      rw [pow_add]
      by_cases hmod : (m + 1) % 2 = 0
      · rw [hmod, pow_zero, one_mul]; omega
      · have hmod1 : (m + 1) % 2 = 1 := by omega
        rw [hmod1, pow_one]; omega

lemma fact_two_double (m : ℕ) :
    ((2 * m).factorial).factorization 2 = m + (m.factorial).factorization 2 := by
  induction m with
  | zero => simp
  | succ k ih =>
    have h1 : (2 * (k + 1)).factorial = 2 * (k + 1) * (2 * k + 1) * (2 * k).factorial := by
      have : 2 * (k + 1) = 2 * k + 2 := by ring
      rw [this, Nat.factorial_succ, Nat.factorial_succ]
      ring
    rw [h1]
    have hne1 : 2 ≠ 0 := by norm_num
    have hne2 : k + 1 ≠ 0 := by omega
    have hne3 : 2 * k + 1 ≠ 0 := by omega
    have hne4 : (2 * k).factorial ≠ 0 := Nat.factorial_ne_zero _
    rw [Nat.factorization_mul (by positivity) hne4,
      Nat.factorization_mul (by positivity) hne3,
      Nat.factorization_mul hne1 hne2]
    simp only [Finsupp.coe_add, Pi.add_apply]
    have h22 : (2 : ℕ).factorization 2 = 1 := Nat.Prime.factorization_self Nat.prime_two
    have hodd : (2 * k + 1).factorization 2 = 0 := by
      rw [Nat.factorization_eq_zero_of_not_dvd]
      omega
    have hkfact : ((k + 1).factorial).factorization 2 =
        (k + 1).factorization 2 + (k.factorial).factorization 2 := by
      rw [Nat.factorial_succ, Nat.factorization_mul hne2 (Nat.factorial_ne_zero k)]
      simp
    omega

lemma fact_two_add_popcount (n : ℕ) : (n.factorial).factorization 2 + popcount n = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [popcount_zero]
    | succ m =>
      by_cases heven : (m + 1) % 2 = 0
      · set k := (m + 1) / 2
        have hmk : m + 1 = 2 * k := by omega
        have hlt : k < m + 1 := by omega
        have hih := ih k hlt
        rw [hmk, fact_two_double k, popcount_two_mul k]
        omega
      · set k := m / 2
        have hmk : m + 1 = 2 * k + 1 := by omega
        have hlt : k < m + 1 := by omega
        have hih := ih k hlt
        rw [hmk, Nat.factorial_succ, Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _)]
        simp only [Finsupp.coe_add, Pi.add_apply]
        have hodd : (2 * k + 1).factorization 2 = 0 := by
          rw [Nat.factorization_eq_zero_of_not_dvd]; omega
        rw [hodd, fact_two_double k, popcount_two_mul_add_one k]
        omega

lemma central_binom_two (j : ℕ) : ((2 * j).choose j).factorization 2 = popcount j := by
  have hmul : (2 * j).choose j * (j.factorial * j.factorial) = (2 * j).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show j ≤ 2 * j by omega)
    have hsub : 2 * j - j = j := by omega
    rw [hsub] at h
    linarith [h]
  have hpos1 : (2 * j).choose j ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (by omega))
  have hpos2 : j.factorial * j.factorial ≠ 0 := Nat.mul_ne_zero (Nat.factorial_ne_zero j) (Nat.factorial_ne_zero j)
  have hfac := congrArg (fun x => x.factorization 2) hmul
  rw [Nat.factorization_mul hpos1 hpos2, Nat.factorization_mul (Nat.factorial_ne_zero j) (Nat.factorial_ne_zero j)] at hfac
  simp only [Finsupp.coe_add, Pi.add_apply] at hfac
  have h1 := fact_two_add_popcount j
  have h2 := fact_two_add_popcount (2 * j)
  rw [popcount_two_mul j] at h2
  omega

lemma fact_q_two_eq (q : ℕ) :
    (q.factorial).factorization 2 + ((2 * (q / 2)).choose (q / 2)).factorization 2 = 2 * (q / 2) := by
  rw [central_binom_two]
  have h1 := fact_two_add_popcount q
  by_cases heven : q % 2 = 0
  · have hq : q = 2 * (q / 2) := by omega
    have hp : popcount q = popcount (q / 2) := by conv_lhs => rw [hq]; exact popcount_two_mul (q / 2)
    omega
  · have hq : q = 2 * (q / 2) + 1 := by omega
    have hp : popcount q = 1 + popcount (q / 2) := by conv_lhs => rw [hq]; exact popcount_two_mul_add_one (q / 2)
    omega

lemma fact_q_two_le (q : ℕ) (hq : 1 ≤ q) : (q.factorial).factorization 2 ≤ q - 1 := by
  have h1 := fact_two_add_popcount q
  have h2 := popcount_pos q (by omega)
  omega

lemma part1_bound (j : ℕ) :
    4 ^ j ≤ (2 * j + 1) * (j + 1) * ((2 * j).choose j / 2 ^ ((2 * j).choose j).factorization 2) := by
  set c := (2 * j).choose j
  set v := c.factorization 2
  set B := c / 2 ^ v
  have hdvd : 2 ^ v ∣ c := Nat.ordProj_dvd c 2
  have hc_eq : 2 ^ v * B = c := Nat.mul_div_cancel' hdvd
  have hv_le : 2 ^ v ≤ j + 1 := by
    dsimp only [v, c]
    rw [central_binom_two j]
    exact two_pow_popcount_le j
  have hsum : 4 ^ j = ∑ i ∈ Finset.range (2 * j + 1), (2 * j).choose i := by
    rw [Nat.sum_range_choose (2 * j)]
    have : 4 ^ j = (2 ^ 2) ^ j := by norm_num
    rw [this, ← pow_mul]
  have hle_c : ∀ i, (2 * j).choose i ≤ c := fun i => by
    dsimp only [c]
    have := Nat.choose_le_middle i (2 * j)
    simpa [Nat.mul_div_cancel_left j (by norm_num : 0 < 2)] using this
  have h4j_le : 4 ^ j ≤ (2 * j + 1) * c := by
    rw [hsum]
    calc ∑ i ∈ Finset.range (2 * j + 1), (2 * j).choose i
        ≤ ∑ _i ∈ Finset.range (2 * j + 1), c := Finset.sum_le_sum (fun i _ => hle_c i)
      _ = (2 * j + 1) * c := by simp
  calc 4 ^ j ≤ (2 * j + 1) * c := h4j_le
    _ = (2 * j + 1) * (2 ^ v * B) := by rw [hc_eq]
    _ = (2 * j + 1) * 2 ^ v * B := by ring
    _ ≤ (2 * j + 1) * (j + 1) * B := Nat.mul_le_mul_right B (Nat.mul_le_mul_left (2 * j + 1) hv_le)

lemma choose_ratio_step (q k : ℕ) (hk : k < q) :
    (2 * k + 1) * ((2 * q).choose (2 * (k + 1)) * q.choose k) =
      (2 * q - 2 * k - 1) * ((2 * q).choose (2 * k) * q.choose (k + 1)) := by
  have h1 : (2 * q).choose (2 * (k + 1)) * ((2 * (k + 1)).factorial * (2 * q - 2 * (k + 1)).factorial) =
      (2 * q).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show 2 * (k + 1) ≤ 2 * q by omega); linarith
  have h2 : (2 * q).choose (2 * k) * ((2 * k).factorial * (2 * q - 2 * k).factorial) =
      (2 * q).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show 2 * k ≤ 2 * q by omega); linarith
  have h3 : q.choose (k + 1) * ((k + 1).factorial * (q - (k + 1)).factorial) =
      q.factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ q by omega); linarith
  have h4 : q.choose k * (k.factorial * (q - k).factorial) =
      q.factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show k ≤ q by omega); linarith
  have hf1 : (2 * (k + 1)).factorial = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
    have : 2 * (k + 1) = 2 * k + 2 := by ring
    rw [this, Nat.factorial_succ, Nat.factorial_succ]; ring
  have hf2 : (2 * q - 2 * k).factorial = (2 * q - 2 * k) * (2 * q - 2 * k - 1) * (2 * q - 2 * (k + 1)).factorial := by
    have ha : (2 * q - 2 * k).factorial = (2 * q - 2 * k) * (2 * q - 2 * k - 1).factorial := by
      have h1' : 2 * q - 2 * k = (2 * q - 2 * k - 1) + 1 := by omega
      conv_lhs => rw [h1', Nat.factorial_succ]
      rw [← h1']
    have hb : (2 * q - 2 * k - 1).factorial = (2 * q - 2 * k - 1) * (2 * q - 2 * (k + 1)).factorial := by
      have h2' : 2 * q - 2 * k - 1 = (2 * q - 2 * (k + 1)) + 1 := by omega
      conv_lhs => rw [h2', Nat.factorial_succ]
      rw [← h2']
    rw [ha, hb, mul_assoc]
  have hf3 : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
  have hf4 : (q - k).factorial = (q - k) * (q - (k + 1)).factorial := by
    have ha : q - k = (q - (k + 1)) + 1 := by omega
    conv_lhs => rw [ha, Nat.factorial_succ]
    rw [← ha]
  set D := (2 * k).factorial * (2 * q - 2 * (k + 1)).factorial * k.factorial * (q - (k + 1)).factorial
  have hDpos : 0 < D := by positivity
  have hmul : (2 * k + 1) * ((2 * q).choose (2 * (k + 1)) * q.choose k) * (2 * (k + 1) * (q - k) * D) =
      (2 * q - 2 * k - 1) * ((2 * q).choose (2 * k) * q.choose (k + 1)) * (2 * (k + 1) * (q - k) * D) := by
    have hL : (2 * k + 1) * ((2 * q).choose (2 * (k + 1)) * q.choose k) * (2 * (k + 1) * (q - k) * D) =
        ((2 * q).choose (2 * (k + 1)) * ((2 * (k + 1)).factorial * (2 * q - 2 * (k + 1)).factorial)) *
        (q.choose k * (k.factorial * (q - k).factorial)) := by
      rw [hf1, hf4]; dsimp only [D]; ring
    have hR : (2 * q - 2 * k - 1) * ((2 * q).choose (2 * k) * q.choose (k + 1)) * (2 * (k + 1) * (q - k) * D) =
        ((2 * q).choose (2 * k) * ((2 * k).factorial * (2 * q - 2 * k).factorial)) *
        (q.choose (k + 1) * ((k + 1).factorial * (q - (k + 1)).factorial)) := by
      have h2qk : 2 * q - 2 * k = 2 * (q - k) := by omega
      rw [hf2, h2qk, hf3]; dsimp only [D]; ring
    rw [hL, hR, h1, h2, h3, h4]
  have hpos : 0 < 2 * (k + 1) * (q - k) * D := by
    have : 0 < q - k := by omega
    positivity
  exact Nat.eq_of_mul_eq_mul_right hpos hmul

lemma choose_ratio_max (q k : ℕ) (hk : k ≤ q) :
    (2 * q).choose (2 * k) * q.choose (q / 2) ≤
      (2 * q).choose (2 * (q / 2)) * q.choose k := by
  by_cases hle : k ≤ q / 2
  · have hinc : ∀ m, m ≤ q / 2 → (2 * q).choose (2 * m) * q.choose (q / 2) ≤
        (2 * q).choose (2 * (q / 2)) * q.choose m := by
      intro m hm
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm
      induction d generalizing m with
      | zero => simp at hd; subst hd; exact le_refl _
      | succ d ih =>
        have hstep := choose_ratio_step q m (by omega)
        have hcmp : 2 * m + 1 ≤ 2 * q - 2 * m - 1 := by omega
        have hle1 : (2 * q).choose (2 * m) * q.choose (m + 1) ≤
            (2 * q).choose (2 * (m + 1)) * q.choose m := by
          have : (2 * m + 1) * ((2 * q).choose (2 * m) * q.choose (m + 1)) ≤
              (2 * q - 2 * m - 1) * ((2 * q).choose (2 * m) * q.choose (m + 1)) :=
            Nat.mul_le_mul_right _ hcmp
          rw [← hstep] at this
          exact Nat.le_of_mul_le_mul_left this (by omega)
        have hih := ih (m + 1) (by omega) (by omega)
        have hpos : 0 < q.choose (m + 1) := Nat.choose_pos (by omega)
        have hmul : (2 * q).choose (2 * m) * q.choose (q / 2) * q.choose (m + 1) ≤
            (2 * q).choose (2 * (q / 2)) * q.choose m * q.choose (m + 1) := by
          calc (2 * q).choose (2 * m) * q.choose (q / 2) * q.choose (m + 1)
              = ((2 * q).choose (2 * m) * q.choose (m + 1)) * q.choose (q / 2) := by ring
            _ ≤ ((2 * q).choose (2 * (m + 1)) * q.choose m) * q.choose (q / 2) := Nat.mul_le_mul_right _ hle1
            _ = ((2 * q).choose (2 * (m + 1)) * q.choose (q / 2)) * q.choose m := by ring
            _ ≤ ((2 * q).choose (2 * (q / 2)) * q.choose (m + 1)) * q.choose m := Nat.mul_le_mul_right _ hih
            _ = (2 * q).choose (2 * (q / 2)) * q.choose m * q.choose (m + 1) := by ring
        exact Nat.le_of_mul_le_mul_right hmul hpos
    exact hinc k hle
  · have hdec : ∀ m, q / 2 ≤ m → m ≤ q →
        (2 * q).choose (2 * m) * q.choose (q / 2) ≤ (2 * q).choose (2 * (q / 2)) * q.choose m := by
      intro m hge hm
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hge
      induction d generalizing m with
      | zero => simp at hd; subst hd; exact le_refl _
      | succ d ih =>
        have hk1 : q / 2 + d < q := by omega
        have hstep := choose_ratio_step q (q / 2 + d) hk1
        have hcmp : 2 * q - 2 * (q / 2 + d) - 1 ≤ 2 * (q / 2 + d) + 1 := by omega
        have hle1 : (2 * q).choose (2 * (q / 2 + d + 1)) * q.choose (q / 2 + d) ≤
            (2 * q).choose (2 * (q / 2 + d)) * q.choose (q / 2 + d + 1) := by
          have : (2 * (q / 2 + d) + 1) * ((2 * q).choose (2 * (q / 2 + d + 1)) * q.choose (q / 2 + d)) ≤
              (2 * (q / 2 + d) + 1) * ((2 * q).choose (2 * (q / 2 + d)) * q.choose (q / 2 + d + 1)) := by
            rw [hstep]
            exact Nat.mul_le_mul_right _ hcmp
          exact Nat.le_of_mul_le_mul_left this (by omega)
        have hih := ih (q / 2 + d) (by omega) (by omega) rfl
        have hpos : 0 < q.choose (q / 2 + d) := Nat.choose_pos (by omega)
        have hkeq : m = q / 2 + d + 1 := by omega
        rw [hkeq]
        have hmul : (2 * q).choose (2 * (q / 2 + d + 1)) * q.choose (q / 2) * q.choose (q / 2 + d) ≤
            (2 * q).choose (2 * (q / 2)) * q.choose (q / 2 + d + 1) * q.choose (q / 2 + d) := by
          calc (2 * q).choose (2 * (q / 2 + d + 1)) * q.choose (q / 2) * q.choose (q / 2 + d)
              = ((2 * q).choose (2 * (q / 2 + d + 1)) * q.choose (q / 2 + d)) * q.choose (q / 2) := by ring
            _ ≤ ((2 * q).choose (2 * (q / 2 + d)) * q.choose (q / 2 + d + 1)) * q.choose (q / 2) :=
                Nat.mul_le_mul_right _ hle1
            _ = ((2 * q).choose (2 * (q / 2 + d)) * q.choose (q / 2)) * q.choose (q / 2 + d + 1) := by ring
            _ ≤ ((2 * q).choose (2 * (q / 2)) * q.choose (q / 2 + d)) * q.choose (q / 2 + d + 1) :=
                Nat.mul_le_mul_right _ hih
            _ = (2 * q).choose (2 * (q / 2)) * q.choose (q / 2 + d + 1) * q.choose (q / 2 + d) := by ring
        exact Nat.le_of_mul_le_mul_right hmul hpos
    exact hdec k (by omega) hk

lemma middle_transversal_identity (q : ℕ) :
    (2 * q).choose q * q.choose (q / 2) * 2 ^ (2 * (q / 2)) =
      2 ^ q * (2 * q).choose (2 * (q / 2)) * (2 * (q / 2)).choose (q / 2) := by
  set j := q / 2
  have h1 : (2 * q).choose q * (q.factorial * q.factorial) = (2 * q).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show q ≤ 2 * q by omega)
    have hsub : 2 * q - q = q := by omega
    rw [hsub] at h; linarith [h]
  have h2 : q.choose j * (j.factorial * (q - j).factorial) = q.factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show j ≤ q by omega); linarith
  have h3 : (2 * q).choose (2 * j) * ((2 * j).factorial * (2 * q - 2 * j).factorial) = (2 * q).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show 2 * j ≤ 2 * q by omega); linarith
  have h4 : (2 * j).choose j * (j.factorial * j.factorial) = (2 * j).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show j ≤ 2 * j by omega)
    have hsub : 2 * j - j = j := by omega
    rw [hsub] at h; linarith [h]
  by_cases heven : q % 2 = 0
  · have hq : q = 2 * j := by omega
    rw [hq]
    ring
  · have hq : q = 2 * j + 1 := by omega
    have hsub1 : q - j = j + 1 := by omega
    have hsub2 : 2 * q - 2 * j = 2 * j + 2 := by omega
    rw [hsub1] at h2
    rw [hsub2] at h3
    have hf1 : (2 * j + 2).factorial = 2 * (j + 1) * q.factorial := by
      have : 2 * j + 2 = q + 1 := by omega
      rw [this, Nat.factorial_succ]; rw [hq]; ring
    have hf2 : (j + 1).factorial = (j + 1) * j.factorial := Nat.factorial_succ j
    have hpow : 2 ^ q = 2 * 2 ^ (2 * j) := by rw [hq, pow_succ']
    set D := q.factorial * j.factorial * (j + 1).factorial * (2 * j).factorial * j.factorial
    have hDpos : 0 < D := by positivity
    have hL : (2 * q).choose q * q.choose j * 2 ^ (2 * j) * D =
        2 ^ (2 * j) * (2 * j).factorial * j.factorial * (2 * q).factorial := by
      calc (2 * q).choose q * q.choose j * 2 ^ (2 * j) * D
          = 2 ^ (2 * j) * (2 * j).factorial * j.factorial *
            ((2 * q).choose q * (q.factorial * (q.choose j * (j.factorial * (j + 1).factorial)))) := by
              dsimp only [D]; ring
        _ = 2 ^ (2 * j) * (2 * j).factorial * j.factorial *
            ((2 * q).choose q * (q.factorial * q.factorial)) := by rw [h2]
        _ = 2 ^ (2 * j) * (2 * j).factorial * j.factorial * (2 * q).factorial := by rw [h1]
    have hR : 2 ^ q * (2 * q).choose (2 * j) * (2 * j).choose j * D =
        2 ^ (2 * j) * (2 * j).factorial * j.factorial * (2 * q).factorial := by
      calc 2 ^ q * (2 * q).choose (2 * j) * (2 * j).choose j * D
          = 2 ^ (2 * j) * j.factorial *
            ((2 * q).choose (2 * j) * ((2 * j).factorial * (2 * (j + 1) * q.factorial))) *
            ((2 * j).choose j * (j.factorial * j.factorial)) := by
              rw [hpow]; dsimp only [D]; rw [hf2]; ring
        _ = 2 ^ (2 * j) * j.factorial *
            ((2 * q).choose (2 * j) * ((2 * j).factorial * (2 * j + 2).factorial)) *
            ((2 * j).choose j * (j.factorial * j.factorial)) := by rw [← hf1]
        _ = 2 ^ (2 * j) * j.factorial * (2 * q).factorial * (2 * j).factorial := by rw [h3, h4]
        _ = 2 ^ (2 * j) * (2 * j).factorial * j.factorial * (2 * q).factorial := by ring
    exact Nat.eq_of_mul_eq_mul_right hDpos (hL.trans hR.symm)

end TwoAdic

section Pairings

def IsPairing {V : Type*} (σ : V → V) : Prop :=
  (∀ v, σ (σ v) = v) ∧ (∀ v, σ v ≠ v)

abbrev Pairing (V : Type*) := {σ : V → V // IsPairing σ}

def Respects {V : Type*} (σ : V → V) (X : Finset V) : Prop :=
  ∀ v ∈ X, σ v ∈ X

def IsTransversal {V : Type*} (σ : V → V) (S : Finset V) : Prop :=
  ∀ v, v ∈ S ↔ σ v ∉ S

instance instDecidableIsPairing {V : Type*} [Fintype V] [DecidableEq V] (σ : V → V) :
    Decidable (IsPairing σ) :=
  inferInstanceAs (Decidable ((∀ v, σ (σ v) = v) ∧ (∀ v, σ v ≠ v)))

instance instDecidableRespects {V : Type*} [DecidableEq V] (σ : V → V) (X : Finset V) :
    Decidable (Respects σ X) :=
  inferInstanceAs (Decidable (∀ v ∈ X, σ v ∈ X))

instance instDecidableIsTransversal {V : Type*} [Fintype V] [DecidableEq V] (σ : V → V) (S : Finset V) :
    Decidable (IsTransversal σ S) :=
  inferInstanceAs (Decidable (∀ v, v ∈ S ↔ σ v ∉ S))

lemma isPairing_inj {V : Type*} {σ : V → V} (hσ : IsPairing σ) : Function.Injective σ :=
  Function.LeftInverse.injective hσ.1

lemma respects_inter {V : Type*} [DecidableEq V] {σ : V → V} {X Y : Finset V}
    (hX : Respects σ X) (hY : Respects σ Y) : Respects σ (X ∩ Y) := by
  intro v hv
  rw [Finset.mem_inter] at hv ⊢
  exact ⟨hX v hv.1, hY v hv.2⟩

lemma respects_union {V : Type*} [DecidableEq V] {σ : V → V} {X Y : Finset V}
    (hX : Respects σ X) (hY : Respects σ Y) : Respects σ (X ∪ Y) := by
  intro v hv
  rw [Finset.mem_union] at hv ⊢
  rcases hv with h | h
  · exact Or.inl (hX v h)
  · exact Or.inr (hY v h)

lemma respects_compl {V : Type*} [Fintype V] [DecidableEq V] {σ : V → V} (hσ : IsPairing σ)
    {X : Finset V} (hX : Respects σ X) : Respects σ (Finset.univ \ X) := by
  intro v hv
  rw [Finset.mem_sdiff] at hv ⊢
  refine ⟨Finset.mem_univ _, ?_⟩
  intro hmem
  have h1 := hX (σ v) hmem
  rw [hσ.1 v] at h1
  exact hv.2 h1

lemma exists_local_pairing {V : Type*} [DecidableEq V] (s : Finset V) (heven : s.card % 2 = 0) :
    ∃ σ : V → V, (∀ v, σ (σ v) = v) ∧ (∀ v ∈ s, σ v ∈ s ∧ σ v ≠ v) ∧ (∀ v, v ∉ s → σ v = v) := by
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    by_cases hs : s = ∅
    · subst hs
      exact ⟨id, fun _ => rfl, fun _ h => by simp at h, fun _ _ => rfl⟩
    · have hpos : 0 < s.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
      have hge2 : 2 ≤ s.card := by omega
      obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
      have hpos2 : 0 < (s.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
      obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos2
      have hab : b ≠ a := (Finset.mem_erase.mp hb).1
      have hbs : b ∈ s := Finset.mem_of_mem_erase hb
      set s' := (s.erase a).erase b
      have hs'card : s'.card = n - 2 := by
        rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]; omega
      obtain ⟨σ', hinv', hin', hout'⟩ := ih (n - 2) (by omega) s' (by omega) hs'card
      let σ : V → V := fun v => if v = a then b else if v = b then a else σ' v
      have ha_ns' : a ∉ s' := by simp [s']
      have hb_ns' : b ∉ s' := by simp [s']
      refine ⟨σ, ?_, ?_, ?_⟩
      · intro v
        dsimp only [σ]
        by_cases hva : v = a
        · subst hva; simp [hab, hab.symm]
        · by_cases hvb : v = b
          · subst hvb; simp [hab, hab.symm]
          · simp only [hva, hvb, ↓reduceIte]
            by_cases hvs' : v ∈ s'
            · have h1 := (hin' v hvs').1
              have hne1 : σ' v ≠ a := fun h => ha_ns' (h ▸ h1)
              have hne2 : σ' v ≠ b := fun h => hb_ns' (h ▸ h1)
              simp [hne1, hne2, hinv' v]
            · rw [hout' v hvs']; simp [hva, hvb, hout' v hvs']
      · intro v hv
        dsimp only [σ]
        by_cases hva : v = a
        · subst hva; simp [hbs, hab]
        · by_cases hvb : v = b
          · subst hvb; simp [ha, hab, hab.symm]
          · simp only [hva, hvb, ↓reduceIte]
            have hvs' : v ∈ s' := Finset.mem_erase.mpr ⟨hvb, Finset.mem_erase.mpr ⟨hva, hv⟩⟩
            obtain ⟨h1, h2⟩ := hin' v hvs'
            exact ⟨Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h1), h2⟩
      · intro v hv
        dsimp only [σ]
        have hva : v ≠ a := fun h => hv (h ▸ ha)
        have hvb : v ≠ b := fun h => hv (h ▸ hbs)
        have hvs' : v ∉ s' := fun h => hv (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
        simp [hva, hvb, hout' v hvs']

lemma exists_orbit_decomp {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (hcard : Fintype.card V = 2 * q) (σ : Pairing V) :
    ∃ e : Fin q × Bool ≃ V, ∀ (i : Fin q) (b : Bool), σ.1 (e (i, b)) = e (i, !b) := by
  have haux : ∀ (m : ℕ) (s : Finset V), s.card = 2 * m → Respects σ.1 s →
      ∃ f : Fin m × Bool → V,
        Function.Injective f ∧
        (∀ x, f x ∈ s) ∧
        (∀ v ∈ s, ∃ x, f x = v) ∧
        (∀ i b, σ.1 (f (i, b)) = f (i, !b)) := by
    intro m
    induction m with
    | zero =>
      intro s hs _
      have hse : s = ∅ := Finset.card_eq_zero.mp hs
      subst hse
      exact ⟨fun x => Fin.elim0 x.1, fun x => Fin.elim0 x.1, fun x => Fin.elim0 x.1,
        fun _ h => by simp at h, fun i => Fin.elim0 i⟩
    | succ m ih =>
      intro s hs hresp
      have hpos : 0 < s.card := by omega
      obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
      have hsa : σ.1 a ∈ s := hresp a ha
      have hne : σ.1 a ≠ a := σ.2.2 a
      set s' := (s.erase a).erase (σ.1 a)
      have hs'card : s'.card = 2 * m := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, hsa⟩), Finset.card_erase_of_mem ha]
        omega
      have hs'resp : Respects σ.1 s' := by
        intro v hv
        simp only [s', Finset.mem_erase] at hv ⊢
        refine ⟨?_, ?_, hresp v hv.2.2⟩
        · intro heq; exact hv.2.1 (isPairing_inj σ.2 heq)
        · intro heq; rw [← σ.2.1 a] at heq; exact hv.1 (isPairing_inj σ.2 heq)
      obtain ⟨f', hinj', hmem', hsurj', hact'⟩ := ih s' hs'card hs'resp
      let f : Fin (m + 1) × Bool → V := fun x =>
        if h : x.1.val < m then f' (⟨x.1.val, h⟩, x.2) else if x.2 then σ.1 a else a
      refine ⟨f, ?_, ?_, ?_, ?_⟩
      · intro ⟨i1, b1⟩ ⟨i2, b2⟩ heq
        dsimp only [f] at heq
        by_cases h1 : i1.val < m <;> by_cases h2 : i2.val < m
        · simp only [h1, h2, ↓reduceDIte] at heq
          have h := hinj' heq
          have hi : i1 = i2 := Fin.ext (congrArg (fun p : Fin m × Bool => p.1.val) h)
          have hb : b1 = b2 := congrArg Prod.snd h
          exact Prod.ext hi hb
        · simp only [h1, h2, ↓reduceDIte] at heq
          have hmem := hmem' (⟨i1.val, h1⟩, b1)
          rw [heq] at hmem
          cases b2 <;> simp [s'] at hmem
        · simp only [h1, h2, ↓reduceDIte] at heq
          have hmem := hmem' (⟨i2.val, h2⟩, b2)
          rw [← heq] at hmem
          cases b1 <;> simp [s'] at hmem
        · simp only [h1, h2, ↓reduceDIte] at heq
          have hi : i1 = i2 := Fin.ext (by omega)
          have hb : b1 = b2 := by
            cases b1 <;> cases b2 <;> simp_all [hne, hne.symm]
          exact Prod.ext hi hb
      · intro ⟨i, b⟩
        dsimp only [f]
        by_cases h : i.val < m
        · simp only [h, ↓reduceDIte]
          exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hmem' (⟨i.val, h⟩, b)))
        · simp only [h, ↓reduceDIte]
          cases b <;> simp [ha, hsa]
      · intro v hv
        by_cases hva : v = a
        · exact ⟨(⟨m, by omega⟩, false), by simp [f, hva]⟩
        · by_cases hvsa : v = σ.1 a
          · exact ⟨(⟨m, by omega⟩, true), by simp [f, hvsa]⟩
          · have hvs' : v ∈ s' := Finset.mem_erase.mpr ⟨hvsa, Finset.mem_erase.mpr ⟨hva, hv⟩⟩
            obtain ⟨⟨i', b'⟩, hf'⟩ := hsurj' v hvs'
            exact ⟨(⟨i'.val, by omega⟩, b'), by simp [f, i'.isLt, hf']⟩
      · intro i b
        dsimp only [f]
        by_cases h : i.val < m
        · simp only [h, ↓reduceDIte]; exact hact' ⟨i.val, h⟩ b
        · simp only [h, ↓reduceDIte]
          cases b <;> simp [σ.2.1]
  obtain ⟨f, hinj, _, hsurj, hact⟩ := haux q Finset.univ (by simp [hcard]) (fun _ _ => Finset.mem_univ _)
  have hbij : Function.Bijective f := ⟨hinj, fun v => hsurj v (Finset.mem_univ v)⟩
  exact ⟨Equiv.ofBijective f hbij, fun i b => hact i b⟩

lemma respects_card_even {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (hcard : Fintype.card V = 2 * q) (σ : Pairing V) (X : Finset V) (hX : Respects σ.1 X) :
    X.card % 2 = 0 := by
  obtain ⟨e, he⟩ := exists_orbit_decomp hcard σ
  let I : Finset (Fin q) := Finset.univ.filter (fun i => e (i, false) ∈ X)
  have hXeq : X = (I ×ˢ (Finset.univ : Finset Bool)).image e := by
    ext v
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true, I, Finset.mem_filter, true_and]
    constructor
    · intro hv
      refine ⟨e.symm v, ?_, e.apply_symm_apply v⟩
      rcases h : e.symm v with ⟨i, b⟩
      have hv' : e (i, b) ∈ X := by
        have : e (e.symm v) = v := e.apply_symm_apply v
        rw [h] at this; rw [this]; exact hv
      cases b with
      | false => exact hv'
      | true =>
        have h1 := hX _ hv'
        rw [he i true] at h1
        exact h1
    · rintro ⟨⟨i, b⟩, hi, rfl⟩
      cases b with
      | false => exact hi
      | true =>
        have h1 := hX _ hi
        rw [he i false] at h1
        exact h1
  rw [hXeq, Finset.card_image_of_injective _ e.injective, Finset.card_product]
  simp

lemma card_respects_layer {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (hcard : Fintype.card V = 2 * q) (σ : Pairing V) (k : ℕ) :
    (Finset.univ.filter (fun X : Finset V => Respects σ.1 X ∧ X.card = 2 * k)).card = q.choose k := by
  obtain ⟨e, he⟩ := exists_orbit_decomp hcard σ
  let mkSet : Finset (Fin q) → Finset V := fun I => (I ×ˢ (Finset.univ : Finset Bool)).image e
  have hmk_card : ∀ I, (mkSet I).card = 2 * I.card := by
    intro I
    dsimp only [mkSet]
    rw [Finset.card_image_of_injective _ e.injective, Finset.card_product]
    simp [mul_comm]
  have hmk_resp : ∀ I, Respects σ.1 (mkSet I) := by
    intro I v hv
    simp only [mkSet, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true] at hv ⊢
    rcases hv with ⟨⟨i, b⟩, hi, rfl⟩
    exact ⟨(i, !b), hi, (he i b).symm⟩
  have hmk_inj : Function.Injective mkSet := by
    intro I1 I2 heq
    ext i
    have hmem : e (i, false) ∈ mkSet I1 ↔ e (i, false) ∈ mkSet I2 := by rw [heq]
    simpa [mkSet, e.injective.eq_iff] using hmem
  have hEq : Finset.univ.filter (fun X : Finset V => Respects σ.1 X ∧ X.card = 2 * k) =
      (Finset.powersetCard k (Finset.univ : Finset (Fin q))).image mkSet := by
    ext X
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    constructor
    · rintro ⟨hR, hC⟩
      let I : Finset (Fin q) := Finset.univ.filter (fun i => e (i, false) ∈ X)
      have hXI : mkSet I = X := by
        ext v
        simp only [mkSet, I, Finset.mem_image, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
          true_and, and_true]
        constructor
        · rintro ⟨⟨i, b⟩, hi, rfl⟩
          cases b with
          | false => exact hi
          | true => simpa [he i false] using hR _ hi
        · intro hv
          refine ⟨e.symm v, ?_, e.apply_symm_apply v⟩
          rcases h : e.symm v with ⟨i, b⟩
          have hv' : e (i, b) ∈ X := by
            have := e.apply_symm_apply v; rw [h] at this; rw [this]; exact hv
          cases b with
          | false => exact hv'
          | true => simpa [he i true] using hR _ hv'
      refine ⟨I, ?_, hXI⟩
      have := hmk_card I; rw [hXI, hC] at this; omega
    · rintro ⟨I, hIc, rfl⟩
      exact ⟨hmk_resp I, by rw [hmk_card I, hIc]⟩
  rw [hEq, Finset.card_image_of_injective _ hmk_inj, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

lemma card_transversal_cuts {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (hcard : Fintype.card V = 2 * q) (σ : Pairing V) :
    (Finset.univ.filter (fun S : Finset V => IsTransversal σ.1 S)).card = 2 ^ q := by
  obtain ⟨e, he⟩ := exists_orbit_decomp hcard σ
  let mkCut : (Fin q → Bool) → Finset V := fun c => Finset.univ.image (fun i : Fin q => e (i, c i))
  have hmk_tr : ∀ c, IsTransversal σ.1 (mkCut c) := by
    intro c v
    rcases h : e.symm v with ⟨i, b⟩
    have hv : v = e (i, b) := by have := e.apply_symm_apply v; rw [h] at this; exact this.symm
    subst hv
    rw [he i b]
    simp only [mkCut, Finset.mem_image, Finset.mem_univ, true_and, e.injective.eq_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨i', rfl, hcb⟩ ⟨i'', rfl, hcb'⟩
      rw [hcb] at hcb'; cases b <;> simp at hcb'
    · intro hnot
      refine ⟨i, rfl, ?_⟩
      cases hb : b <;> cases hc : c i <;> simp_all
  have hmk_inj : Function.Injective mkCut := by
    intro c1 c2 heq
    funext i
    have hmem : e (i, c1 i) ∈ mkCut c2 := by rw [← heq]; simp [mkCut]
    simp only [mkCut, Finset.mem_image, Finset.mem_univ, true_and, e.injective.eq_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨i', rfl, hcb⟩
    exact hcb.symm
  have hEq : Finset.univ.filter (fun S : Finset V => IsTransversal σ.1 S) =
      Finset.univ.image mkCut := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro htr
      let c : Fin q → Bool := fun i => decide (e (i, true) ∈ S)
      refine ⟨c, ?_⟩
      ext v
      rcases h : e.symm v with ⟨i, b⟩
      have hv : v = e (i, b) := by have := e.apply_symm_apply v; rw [h] at this; exact this.symm
      subst hv
      simp only [mkCut, Finset.mem_image, Finset.mem_univ, true_and, e.injective.eq_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨i', hi', hcb⟩
        subst hi'
        dsimp only [c] at hcb
        by_cases h1 : e (i', true) ∈ S
        · simp only [h1, decide_true] at hcb; rw [← hcb]; exact h1
        · simp only [h1, decide_false] at hcb
          rw [← hcb]
          have h2 := (htr (e (i', false))).mpr
          rw [he i' false] at h2
          exact h2 h1
      · intro hvS
        refine ⟨i, rfl, ?_⟩
        dsimp only [c]
        cases b with
        | true => simp [hvS]
        | false =>
          have h1 := (htr (e (i, false))).mp hvS
          rw [he i false] at h1
          simp only [Bool.not_false] at h1
          simp [h1]
    · rintro ⟨c, rfl⟩
      exact hmk_tr c
  rw [hEq, Finset.card_image_of_injective _ hmk_inj, Finset.card_univ, Fintype.card_pi]
  simp

lemma transversal_card_eq {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (hcard : Fintype.card V = 2 * q) (σ : Pairing V) (S : Finset V) (htr : IsTransversal σ.1 S) :
    S.card = q := by
  have hdisj : Disjoint S (S.image σ.1) := by
    rw [Finset.disjoint_left]
    intro v hv hmem
    rcases Finset.mem_image.mp hmem with ⟨u, hu, rfl⟩
    exact (htr u).mp hu hv
  have hunion : S ∪ S.image σ.1 = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, iff_true]
    by_cases hv : v ∈ S
    · exact Or.inl hv
    · right
      refine ⟨σ.1 v, ?_, σ.2.1 v⟩
      by_contra hnot
      have := (htr (σ.1 v)).mpr
      rw [σ.2.1 v] at this
      exact hnot (this hv)
  have hsum : S.card + (S.image σ.1).card = 2 * q := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, hcard]
  rw [Finset.card_image_of_injective _ (isPairing_inj σ.2)] at hsum
  omega

lemma card_transversal_pairings {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (hcard : Fintype.card V = 2 * q) (S : Finset V) (hS : S.card = q) :
    (Finset.univ.filter (fun σ : Pairing V => IsTransversal σ.1 S)).card = q.factorial := by
  have hSc : (Finset.univ \ S).card = q := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, hcard, hS]; omega
  let e1 : ↥S ≃ Fin q := Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans hS)
  let e2 : ↥(Finset.univ \ S) ≃ Fin q := Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans hSc)
  let mkP : (↥S ≃ ↥(Finset.univ \ S)) → Pairing V := fun f =>
    ⟨fun v => if h : v ∈ S then (f ⟨v, h⟩).val else (f.symm ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩).val,
      by
        refine ⟨?_, ?_⟩
        · intro v
          by_cases hv : v ∈ S
          · simp only [hv, ↓reduceDIte]
            have hns : (f ⟨v, hv⟩).val ∉ S := (Finset.mem_sdiff.mp (f ⟨v, hv⟩).2).2
            simp [hns]
          · simp only [hv, ↓reduceDIte]
            have hin : (f.symm ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩⟩).val ∈ S :=
              (f.symm ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩⟩).2
            simp [hin]
        · intro v heq
          by_cases hv : v ∈ S
          · simp only [hv, ↓reduceDIte] at heq
            have hns : (f ⟨v, hv⟩).val ∉ S := (Finset.mem_sdiff.mp (f ⟨v, hv⟩).2).2
            rw [heq] at hns
            exact hns hv
          · simp only [hv, ↓reduceDIte] at heq
            have hin : (f.symm ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩⟩).val ∈ S :=
              (f.symm ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩⟩).2
            rw [heq] at hin
            exact hv hin⟩
  have hmk_tr : ∀ f, IsTransversal (mkP f).1 S := by
    intro f v
    dsimp only [mkP]
    by_cases hv : v ∈ S
    · simp only [hv, ↓reduceDIte, true_iff]
      exact (Finset.mem_sdiff.mp (f ⟨v, hv⟩).2).2
    · simp only [hv, ↓reduceDIte, false_iff, not_not]
      exact (f.symm ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩⟩).2
  have hmk_inj : Function.Injective mkP := by
    intro f1 f2 heq
    ext ⟨v, hv⟩
    have h1 := congrFun (congrArg Subtype.val heq) v
    simpa [mkP, hv] using h1
  have hEq : Finset.univ.filter (fun σ : Pairing V => IsTransversal σ.1 S) =
      Finset.univ.image mkP := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro htr
      let toF : ↥S → ↥(Finset.univ \ S) := fun x =>
        ⟨σ.1 x.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (htr x.val).mp x.2⟩⟩
      let invF : ↥(Finset.univ \ S) → ↥S := fun y =>
        ⟨σ.1 y.val, by
          by_contra hnot
          have h1 := (htr (σ.1 y.val)).mpr
          rw [σ.2.1 y.val] at h1
          exact hnot (h1 (Finset.mem_sdiff.mp y.2).2)⟩
      let f : ↥S ≃ ↥(Finset.univ \ S) :=
        ⟨toF, invF, fun x => Subtype.ext (σ.2.1 x.val), fun y => Subtype.ext (σ.2.1 y.val)⟩
      refine ⟨f, Subtype.ext ?_⟩
      funext v
      dsimp only [mkP, f, toF, invF]
      by_cases hv : v ∈ S <;> simp [hv]
    · rintro ⟨f, rfl⟩
      exact hmk_tr f
  rw [hEq, Finset.card_image_of_injective _ hmk_inj, Finset.card_univ]
  have heq_card : Fintype.card (↥S ≃ ↥(Finset.univ \ S)) = Fintype.card (Equiv.Perm (Fin q)) :=
    Fintype.card_congr ⟨fun f => e1.symm.trans (f.trans e2), fun p => e1.trans (p.trans e2.symm),
      fun f => by ext x; simp, fun p => by ext x; simp⟩
  rw [heq_card, Fintype.card_perm, Fintype.card_fin]

lemma pairing_walsh_single {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (hcard : Fintype.card V = 2 * q) (σ : Pairing V) (S : Finset V) :
    ∑ X ∈ Finset.univ.filter (fun X : Finset V => Respects σ.1 X),
        ((-1 : ℤ) ^ (X.card / 2 + (X ∩ S).card)) =
      if IsTransversal σ.1 S then (2 : ℤ) ^ q else 0 := by
  obtain ⟨e, he⟩ := exists_orbit_decomp hcard σ
  let mkSet : Finset (Fin q) → Finset V := fun I => (I ×ˢ (Finset.univ : Finset Bool)).image e
  have hmk_inj : Function.Injective mkSet := by
    intro I1 I2 heq
    ext i
    have hmem : e (i, false) ∈ mkSet I1 ↔ e (i, false) ∈ mkSet I2 := by rw [heq]
    simpa [mkSet, e.injective.eq_iff] using hmem
  have hEq : Finset.univ.filter (fun X : Finset V => Respects σ.1 X) =
      (Finset.univ : Finset (Finset (Fin q))).image mkSet := by
    ext X
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hR
      let I : Finset (Fin q) := Finset.univ.filter (fun i => e (i, false) ∈ X)
      refine ⟨I, ?_⟩
      ext v
      simp only [mkSet, I, Finset.mem_image, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
        true_and, and_true]
      constructor
      · rintro ⟨⟨i, b⟩, hi, rfl⟩
        cases b with
        | false => exact hi
        | true => simpa [he i false] using hR _ hi
      · intro hv
        refine ⟨e.symm v, ?_, e.apply_symm_apply v⟩
        rcases h : e.symm v with ⟨i, b⟩
        have hv' : e (i, b) ∈ X := by
          have := e.apply_symm_apply v; rw [h] at this; rw [this]; exact hv
        cases b with
        | false => exact hv'
        | true => simpa [he i true] using hR _ hv'
    · rintro ⟨I, rfl⟩ v hv
      simp only [mkSet, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true] at hv ⊢
      rcases hv with ⟨⟨i, b⟩, hi, rfl⟩
      exact ⟨(i, !b), hi, (he i b).symm⟩
  rw [hEq, Finset.sum_image (fun _ _ _ _ h => hmk_inj h)]
  let g : Fin q → ℤ := fun i =>
    (-1 : ℤ) ^ (1 + (if e (i, false) ∈ S then 1 else 0) + (if e (i, true) ∈ S then 1 else 0))
  have hterm : ∀ I : Finset (Fin q),
      (-1 : ℤ) ^ ((mkSet I).card / 2 + (mkSet I ∩ S).card) = ∏ i ∈ I, g i := by
    intro I
    have hcardI : (mkSet I).card / 2 = I.card := by
      dsimp only [mkSet]
      rw [Finset.card_image_of_injective _ e.injective, Finset.card_product]
      simp
    have hinter : (mkSet I ∩ S).card =
        ∑ i ∈ I, ((if e (i, false) ∈ S then 1 else 0) + (if e (i, true) ∈ S then 1 else 0)) := by
      have hbi : mkSet I ∩ S = I.biUnion (fun i => ({e (i, false), e (i, true)} : Finset V) ∩ S) := by
        ext v
        simp only [Finset.mem_inter, mkSet, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true,
          Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨⟨i, b⟩, hi, rfl⟩, hvS⟩
          refine ⟨i, hi, ?_, hvS⟩
          cases b <;> simp
        · rintro ⟨i, hi, hpair, hvS⟩
          rcases hpair with rfl | rfl
          · exact ⟨⟨(i, false), hi, rfl⟩, hvS⟩
          · exact ⟨⟨(i, true), hi, rfl⟩, hvS⟩
      have hdisj : (I : Set (Fin q)).PairwiseDisjoint
          (fun i => ({e (i, false), e (i, true)} : Finset V) ∩ S) := by
        intro i1 _ i2 _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro v h1 h2
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1.1 with rfl | rfl <;> rcases h2.1 with h | h <;>
          exact hne (congrArg Prod.fst (e.injective h))
      rw [hbi, Finset.card_biUnion hdisj]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hne01 : e (i, false) ≠ e (i, true) := fun h => by
        have := congrArg Prod.snd (e.injective h); cases this
      by_cases h0 : e (i, false) ∈ S <;> by_cases h1 : e (i, true) ∈ S
      · have : ({e (i, false), e (i, true)} : Finset V) ∩ S = {e (i, false), e (i, true)} := by
          ext v; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun h => h.1, fun h => ⟨h, by rcases h with rfl | rfl <;> assumption⟩⟩
        rw [this, Finset.card_pair hne01]; simp [h0, h1]
      · have : ({e (i, false), e (i, true)} : Finset V) ∩ S = {e (i, false)} := by
          ext v; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hv⟩
            · rfl
            · exact absurd hv h1
          · rintro rfl; exact ⟨Or.inl rfl, h0⟩
        rw [this]; simp [h0, h1]
      · have : ({e (i, false), e (i, true)} : Finset V) ∩ S = {e (i, true)} := by
          ext v; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hv⟩
            · exact absurd hv h0
            · rfl
          · rintro rfl; exact ⟨Or.inr rfl, h1⟩
        rw [this]; simp [h0, h1]
      · have : ({e (i, false), e (i, true)} : Finset V) ∩ S = ∅ := by
          ext v; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false]
          rintro ⟨rfl | rfl, hv⟩
          · exact h0 hv
          · exact h1 hv
        rw [this]; simp [h0, h1]
    rw [hcardI, hinter]
    have hsum_eq : I.card + ∑ i ∈ I, ((if e (i, false) ∈ S then 1 else 0) + (if e (i, true) ∈ S then 1 else 0)) =
        ∑ i ∈ I, (1 + (if e (i, false) ∈ S then 1 else 0) + (if e (i, true) ∈ S then 1 else 0)) := by
      have hcard_sum : I.card = ∑ _i ∈ I, 1 := by simp
      rw [hcard_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => by omega)
    rw [hsum_eq, ← Finset.prod_pow_eq_pow_sum]
  simp_rw [hterm]
  have hprod : ∑ I : Finset (Fin q), ∏ i ∈ I, g i = ∏ i : Fin q, (1 + g i) := by
    have h := Finset.prod_add g (fun _ : Fin q => (1 : ℤ)) Finset.univ
    have h1 : ∏ i : Fin q, (g i + 1) = ∏ i : Fin q, (1 + g i) :=
      Finset.prod_congr rfl (fun i _ => add_comm _ _)
    simpa [Finset.powerset_univ, h1] using h.symm
  rw [hprod]
  by_cases htr : IsTransversal σ.1 S
  · simp only [htr, ↓reduceIte]
    have heach : ∀ i : Fin q, 1 + g i = 2 := by
      intro i
      dsimp only [g]
      have hiff := htr (e (i, false))
      rw [he i false] at hiff
      by_cases h0 : e (i, false) ∈ S
      · have h1 : e (i, true) ∉ S := hiff.mp h0
        simp [h0, h1]
      · have h1 : e (i, true) ∈ S := by by_contra hnot; exact h0 (hiff.mpr hnot)
        simp [h0, h1]
    simp [heach]
  · simp only [htr, ↓reduceIte]
    have hex : ∃ i : Fin q, 1 + g i = 0 := by
      by_contra hall
      push_neg at hall
      apply htr
      intro v
      rcases h : e.symm v with ⟨i, b⟩
      have hv : v = e (i, b) := by have := e.apply_symm_apply v; rw [h] at this; exact this.symm
      subst hv
      rw [he i b]
      have hne0 := hall i
      dsimp only [g] at hne0
      cases b <;> by_cases h0 : e (i, false) ∈ S <;> by_cases h1 : e (i, true) ∈ S <;> simp_all
    rcases hex with ⟨i0, hi0⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i0) hi0

lemma full_pairing_of_lattice {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (hcard : Fintype.card V = 2 * q) (F : Finset (Finset V))
    (heven : ∀ X ∈ F, X.card % 2 = 0)
    (hclosed : ∀ X ∈ F, ∀ Y ∈ F, X ∩ Y ∈ F ∧ X ∪ Y ∈ F) (j : ℕ) :
    (F.filter (fun X => X.card = 2 * j)).card ≤ q.choose j ∧
    ((F.filter (fun X => X.card = 2 * j)).card = q.choose j →
      ∃ σ : Pairing V, ∀ X : Finset V, X.card = 2 * j → (X ∈ F ↔ Respects σ.1 X)) := by
  let cls : V → Finset V := fun u => Finset.univ.filter (fun v => ∀ X ∈ F, u ∈ X ↔ v ∈ X)
  have hcls_mem : ∀ u, u ∈ cls u := fun u => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => Iff.rfl⟩
  have hcls_eq : ∀ u v, v ∈ cls u → cls v = cls u := by
    intro u v hv
    have hiff := (Finset.mem_filter.mp hv).2
    ext w
    simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h X hX => (hiff X hX).trans (h X hX), fun h X hX => (hiff X hX).symm.trans (h X hX)⟩
  have hcls_even : ∀ u, (cls u).card % 2 = 0 := by
    intro u
    have hinf_mem : ∀ (G : Finset (Finset V)) (hG : G.Nonempty) (v : V),
        v ∈ G.inf' hG id ↔ ∀ X ∈ G, v ∈ X := by
      intro G
      induction G using Finset.cons_induction with
      | empty => intro hG; exact absurd hG Finset.not_nonempty_empty
      | cons a s ha ih =>
        intro _ v
        by_cases hs : s.Nonempty
        · rw [Finset.inf'_cons hs]
          simp only [Finset.mem_inter, Finset.mem_cons]
          rw [ih hs v]
          simp only [id_eq]
          exact ⟨fun ⟨h1, h2⟩ X hX => hX.elim (fun h => h ▸ h1) (h2 X),
            fun h => ⟨h a (Or.inl rfl), fun X hX => h X (Or.inr hX)⟩⟩
        · have hse : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
          subst hse
          simp
    have hsup_mem : ∀ (G : Finset (Finset V)) (hG : G.Nonempty) (v : V),
        v ∈ G.sup' hG id ↔ ∃ X ∈ G, v ∈ X := by
      intro G
      induction G using Finset.cons_induction with
      | empty => intro hG; exact absurd hG Finset.not_nonempty_empty
      | cons a s ha ih =>
        intro _ v
        by_cases hs : s.Nonempty
        · rw [Finset.sup'_cons hs]
          simp only [Finset.mem_union, Finset.mem_cons]
          rw [ih hs v]
          simp only [id_eq]
          exact ⟨fun h => h.elim (fun h1 => ⟨a, Or.inl rfl, h1⟩) (fun ⟨X, hX, hv⟩ => ⟨X, Or.inr hX, hv⟩),
            fun ⟨X, hX, hv⟩ => hX.elim (fun h => Or.inl (h ▸ hv)) (fun h => Or.inr ⟨X, h, hv⟩)⟩
        · have hse : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
          subst hse
          simp
    let Fu := F.filter (fun X => u ∈ X)
    by_cases hFu : Fu.Nonempty
    · let Mu : Finset V := Fu.inf' hFu id
      have hMuF : Mu ∈ F := by
        have hstep : ∀ (G : Finset (Finset V)) (hG : G.Nonempty), (∀ X ∈ G, X ∈ F) → G.inf' hG id ∈ F := by
          intro G
          induction G using Finset.cons_induction with
          | empty => intro hG; exact absurd hG Finset.not_nonempty_empty
          | cons a s ha ih =>
            intro _ hsub
            by_cases hs : s.Nonempty
            · rw [Finset.inf'_cons hs]
              exact (hclosed a (hsub a (Finset.mem_cons_self _ _)) _
                (ih hs (fun X hX => hsub X (Finset.mem_cons_of_mem hX)))).1
            · have hse : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
              subst hse
              simpa using hsub a (Finset.mem_cons_self _ _)
        exact hstep Fu hFu (fun X hX => (Finset.mem_filter.mp hX).1)
      have hMu_mem : ∀ v, v ∈ Mu ↔ ∀ X ∈ F, u ∈ X → v ∈ X := by
        intro v
        rw [hinf_mem Fu hFu v]
        simp only [Fu, Finset.mem_filter]
        exact ⟨fun h X hX huX => h X ⟨hX, huX⟩, fun h X hX => h X hX.1 hX.2⟩
      let Fsub := F.filter (fun X => X ⊆ Mu ∧ u ∉ X)
      by_cases hFsub : Fsub.Nonempty
      · let Msub : Finset V := Fsub.sup' hFsub id
        have hMsubF : Msub ∈ F := by
          have hstep : ∀ (G : Finset (Finset V)) (hG : G.Nonempty), (∀ X ∈ G, X ∈ F) → G.sup' hG id ∈ F := by
            intro G
            induction G using Finset.cons_induction with
            | empty => intro hG; exact absurd hG Finset.not_nonempty_empty
            | cons a s ha ih =>
              intro _ hsub
              by_cases hs : s.Nonempty
              · rw [Finset.sup'_cons hs]
                exact (hclosed a (hsub a (Finset.mem_cons_self _ _)) _
                  (ih hs (fun X hX => hsub X (Finset.mem_cons_of_mem hX)))).2
              · have hse : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
                subst hse
                simpa using hsub a (Finset.mem_cons_self _ _)
          exact hstep Fsub hFsub (fun X hX => (Finset.mem_filter.mp hX).1)
        have hMsub_le : Msub ⊆ Mu := Finset.sup'_le hFsub _ (fun X hX => (Finset.mem_filter.mp hX).2.1)
        have hcls_eq_sdiff : cls u = Mu \ Msub := by
          ext v
          rw [Finset.mem_sdiff, hMu_mem v, hsup_mem Fsub hFsub v]
          simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and, Fsub, not_exists, not_and]
          constructor
          · intro hiff
            refine ⟨fun X hX huX => (hiff X hX).mp huX, fun X ⟨hXF, _, huX⟩ hvX => huX ((hiff X hXF).mpr hvX)⟩
          · rintro ⟨h1, h2⟩ X hXF
            refine ⟨h1 X hXF, fun hvX => ?_⟩
            by_contra huX
            have hXM : X ∩ Mu ∈ F := (hclosed X hXF Mu hMuF).1
            have hvXM : v ∈ X ∩ Mu := Finset.mem_inter.mpr ⟨hvX, (hMu_mem v).mpr h1⟩
            have huXM : u ∉ X ∩ Mu := fun h => huX (Finset.mem_inter.mp h).1
            exact h2 (X ∩ Mu) ⟨hXM, Finset.inter_subset_right, huXM⟩ hvXM
        rw [hcls_eq_sdiff, Finset.card_sdiff_of_subset hMsub_le]
        have h1 := heven Mu hMuF
        have h2 := heven Msub hMsubF
        have hle := Finset.card_le_card hMsub_le
        omega
      · have hcls_eq_Mu : cls u = Mu := by
          ext v
          simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and, hMu_mem]
          constructor
          · intro hiff X hX huX; exact (hiff X hX).mp huX
          · intro h1 X hXF
            refine ⟨h1 X hXF, fun hvX => ?_⟩
            by_contra huX
            have hXM : X ∩ Mu ∈ F := (hclosed X hXF Mu hMuF).1
            have huXM : u ∉ X ∩ Mu := fun h => huX (Finset.mem_inter.mp h).1
            exact hFsub ⟨X ∩ Mu, Finset.mem_filter.mpr ⟨hXM, Finset.inter_subset_right, huXM⟩⟩
        rw [hcls_eq_Mu]
        exact heven Mu hMuF
    · by_cases hFne : F.Nonempty
      · let U : Finset V := F.sup' hFne id
        have hUF : U ∈ F := by
          have hstep : ∀ (G : Finset (Finset V)) (hG : G.Nonempty), (∀ X ∈ G, X ∈ F) → G.sup' hG id ∈ F := by
            intro G
            induction G using Finset.cons_induction with
            | empty => intro hG; exact absurd hG Finset.not_nonempty_empty
            | cons a s ha ih =>
              intro _ hsub
              by_cases hs : s.Nonempty
              · rw [Finset.sup'_cons hs]
                exact (hclosed a (hsub a (Finset.mem_cons_self _ _)) _
                  (ih hs (fun X hX => hsub X (Finset.mem_cons_of_mem hX)))).2
              · have hse : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
                subst hse
                simpa using hsub a (Finset.mem_cons_self _ _)
          exact hstep F hFne (fun X hX => hX)
        have hcls_eq_sdiff : cls u = Finset.univ \ U := by
          ext v
          rw [Finset.mem_sdiff, hsup_mem F hFne v]
          simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
          constructor
          · intro hiff X hXF hvX
            have huX := (hiff X hXF).mpr hvX
            exact hFu ⟨X, Finset.mem_filter.mpr ⟨hXF, huX⟩⟩
          · intro hnot X hXF
            refine ⟨fun huX => absurd ⟨X, Finset.mem_filter.mpr ⟨hXF, huX⟩⟩ hFu,
              fun hvX => absurd hvX (hnot X hXF)⟩
        rw [hcls_eq_sdiff, Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, hcard]
        have hUev := heven U hUF
        have hUle : U.card ≤ 2 * q := by rw [← hcard]; exact Finset.card_le_univ U
        omega
      · have hFe : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hFne
        have hcls_univ : cls u = Finset.univ := by ext v; simp [cls, hFe]
        rw [hcls_univ, Finset.card_univ, hcard]; omega
  have hpair_cls : ∀ C : Finset V, C.card % 2 = 0 →
      ∃ τ : V → V, (∀ v, τ (τ v) = v) ∧ (∀ v ∈ C, τ v ∈ C ∧ τ v ≠ v) ∧ (∀ v, v ∉ C → τ v = v) :=
    exists_local_pairing
  choose τ hτ_inv hτ_in hτ_out using fun u => hpair_cls (cls u) (hcls_even u)
  let pick : (C : Finset V) → C.Nonempty → V := fun C hC =>
    C.toList.head (by rw [List.ne_nil_iff_length_pos, Finset.length_toList]; exact Finset.card_pos.mpr hC)
  have hpick_mem : ∀ (C : Finset V) (hC : C.Nonempty), pick C hC ∈ C := fun C hC =>
    Finset.mem_toList.mp (List.head_mem _)
  have hpick_eq : ∀ (C1 C2 : Finset V) (h1 : C1.Nonempty) (h2 : C2.Nonempty), C1 = C2 → pick C1 h1 = pick C2 h2 := by
    intro C1 C2 h1 h2 heq; subst heq; rfl
  have hcls_pick : ∀ u, cls (pick (cls u) ⟨u, hcls_mem u⟩) = cls u :=
    fun u => hcls_eq u (pick (cls u) ⟨u, hcls_mem u⟩) (hpick_mem (cls u) ⟨u, hcls_mem u⟩)
  let σ : Pairing V := ⟨fun v => τ (pick (cls v) ⟨v, hcls_mem v⟩) v, by
    refine ⟨?_, ?_⟩
    · intro v
      have hv_in : v ∈ cls (pick (cls v) ⟨v, hcls_mem v⟩) := by rw [hcls_pick v]; exact hcls_mem v
      have htv_in : τ (pick (cls v) ⟨v, hcls_mem v⟩) v ∈ cls (pick (cls v) ⟨v, hcls_mem v⟩) :=
        (hτ_in (pick (cls v) ⟨v, hcls_mem v⟩) v hv_in).1
      rw [hcls_pick v] at htv_in
      have hclseq : cls (τ (pick (cls v) ⟨v, hcls_mem v⟩) v) = cls v := hcls_eq v _ htv_in
      have hpeq : pick (cls (τ (pick (cls v) ⟨v, hcls_mem v⟩) v))
            ⟨τ (pick (cls v) ⟨v, hcls_mem v⟩) v, hcls_mem (τ (pick (cls v) ⟨v, hcls_mem v⟩) v)⟩ =
          pick (cls v) ⟨v, hcls_mem v⟩ :=
        hpick_eq _ _ ⟨τ (pick (cls v) ⟨v, hcls_mem v⟩) v, hcls_mem _⟩ ⟨v, hcls_mem v⟩ hclseq
      dsimp only
      rw [hpeq]
      exact hτ_inv (pick (cls v) ⟨v, hcls_mem v⟩) v
    · intro v
      have hv_in : v ∈ cls (pick (cls v) ⟨v, hcls_mem v⟩) := by rw [hcls_pick v]; exact hcls_mem v
      exact (hτ_in (pick (cls v) ⟨v, hcls_mem v⟩) v hv_in).2⟩
  have hF_resp : ∀ X ∈ F, Respects σ.1 X := by
    intro X hXF v hvX
    have hv_in : v ∈ cls (pick (cls v) ⟨v, hcls_mem v⟩) := by rw [hcls_pick v]; exact hcls_mem v
    have htv_in : σ.1 v ∈ cls v := by
      have h1 := (hτ_in (pick (cls v) ⟨v, hcls_mem v⟩) v hv_in).1
      rwa [hcls_pick v] at h1
    exact ((Finset.mem_filter.mp htv_in).2 X hXF).mp hvX
  have hsub : F.filter (fun X => X.card = 2 * j) ⊆
      Finset.univ.filter (fun X : Finset V => Respects σ.1 X ∧ X.card = 2 * j) := by
    intro X hX
    rcases Finset.mem_filter.mp hX with ⟨hXF, hXC⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF_resp X hXF, hXC⟩
  have hle : (F.filter (fun X => X.card = 2 * j)).card ≤ q.choose j := by
    rw [← card_respects_layer hcard σ j]
    exact Finset.card_le_card hsub
  refine ⟨hle, fun heq => ⟨σ, fun X hXC => ?_⟩⟩
  have hset_eq : F.filter (fun X => X.card = 2 * j) =
      Finset.univ.filter (fun X : Finset V => Respects σ.1 X ∧ X.card = 2 * j) :=
    Finset.eq_of_subset_of_card_le hsub (by rw [card_respects_layer hcard σ j, heq])
  have hmem : X ∈ F.filter (fun X => X.card = 2 * j) ↔
      X ∈ Finset.univ.filter (fun X : Finset V => Respects σ.1 X ∧ X.card = 2 * j) := by rw [hset_eq]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hXC, and_true] at hmem
  exact hmem

end Pairings

section LayerUniformAndWalsh

def layerCount {V : Type*} [Fintype V] [DecidableEq V] (w : Pairing V → ℤ) (X : Finset V) : ℤ :=
  ∑ σ : Pairing V, if Respects σ.1 X then w σ else 0

def transCount {V : Type*} [Fintype V] [DecidableEq V] (w : Pairing V → ℤ) (S : Finset V) : ℤ :=
  ∑ σ : Pairing V, if IsTransversal σ.1 S then w σ else 0

lemma layerCount_compl {V : Type*} [Fintype V] [DecidableEq V] (w : Pairing V → ℤ) (X : Finset V) :
    layerCount w (Finset.univ \ X) = layerCount w X := by
  dsimp only [layerCount]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  have hiff : Respects σ.1 (Finset.univ \ X) ↔ Respects σ.1 X := by
    refine ⟨fun h => ?_, respects_compl σ.2⟩
    have h1 := respects_compl σ.2 h
    have heq : Finset.univ \ (Finset.univ \ X) = X := by
      ext v; simp
    rwa [heq] at h1
  simp [hiff]

lemma double_count_layer {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (hcard : Fintype.card V = 2 * q) (w : Pairing V → ℤ) (k : ℕ) :
    ∑ X ∈ Finset.univ.filter (fun X : Finset V => X.card = 2 * k), layerCount w X =
      (q.choose k : ℤ) * ∑ σ : Pairing V, w σ := by
  dsimp only [layerCount]
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_filter]
  have hcard_eq : (Finset.univ.filter (fun X : Finset V => X.card = 2 * k ∧ Respects σ.1 X)).card = q.choose k := by
    rw [← card_respects_layer hcard σ k]
    congr 1; ext X; simp [and_comm]
  rw [hcard_eq, nsmul_eq_mul]

lemma double_count_trans {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (hcard : Fintype.card V = 2 * q) (w : Pairing V → ℤ) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset V => S.card = q), transCount w S =
      (2 : ℤ) ^ q * ∑ σ : Pairing V, w σ := by
  dsimp only [transCount]
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_filter]
  have hEq : Finset.univ.filter (fun S : Finset V => S.card = q ∧ IsTransversal σ.1 S) =
      Finset.univ.filter (fun S : Finset V => IsTransversal σ.1 S) := by
    ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨transversal_card_eq hcard σ S h, h⟩⟩
  rw [hEq, card_transversal_cuts hcard σ, nsmul_eq_mul]
  norm_cast

lemma signed_walsh {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (hcard : Fintype.card V = 2 * q) (w : Pairing V → ℤ) (S : Finset V) :
    ∑ X ∈ Finset.univ.filter (fun X : Finset V => X.card % 2 = 0),
        layerCount w X * (-1 : ℤ) ^ (X.card / 2 + (X ∩ S).card) =
      (2 : ℤ) ^ q * transCount w S := by
  have hL : ∑ X ∈ Finset.univ.filter (fun X : Finset V => X.card % 2 = 0),
      layerCount w X * (-1 : ℤ) ^ (X.card / 2 + (X ∩ S).card) =
      ∑ σ : Pairing V, w σ *
        ∑ X ∈ Finset.univ.filter (fun X : Finset V => Respects σ.1 X),
          (-1 : ℤ) ^ (X.card / 2 + (X ∩ S).card) := by
    dsimp only [layerCount]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    have hsplit : ∀ X : Finset V,
        (if Respects σ.1 X then w σ else 0) * (-1 : ℤ) ^ (X.card / 2 + (X ∩ S).card) =
        if Respects σ.1 X then w σ * (-1 : ℤ) ^ (X.card / 2 + (X ∩ S).card) else 0 := by
      intro X; split_ifs <;> simp
    simp_rw [hsplit]
    rw [← Finset.sum_filter, Finset.filter_filter, ← Finset.mul_sum]
    congr 2; ext X; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨respects_card_even hcard σ X h, h⟩⟩
  rw [hL]
  simp_rw [pairing_walsh_single hcard]
  dsimp only [transCount]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  split_ifs <;> ring

lemma walsh_orthogonality {V : Type*} [Fintype V] [DecidableEq V] (X Y : Finset V) :
    ∑ S : Finset V, (-1 : ℤ) ^ ((X ∩ S).card + (Y ∩ S).card) =
      if X = Y then (2 : ℤ) ^ (Fintype.card V) else 0 := by
  let g : V → ℤ := fun v => (-1 : ℤ) ^ ((if v ∈ X then 1 else 0) + (if v ∈ Y then 1 else 0))
  have hterm : ∀ S : Finset V, (-1 : ℤ) ^ ((X ∩ S).card + (Y ∩ S).card) = ∏ v ∈ S, g v := by
    intro S
    have h1 : (X ∩ S).card = ∑ v ∈ S, if v ∈ X then 1 else 0 := by
      rw [← Finset.card_filter]; congr 1; ext v; simp [and_comm]
    have h2 : (Y ∩ S).card = ∑ v ∈ S, if v ∈ Y then 1 else 0 := by
      rw [← Finset.card_filter]; congr 1; ext v; simp [and_comm]
    rw [h1, h2, ← Finset.sum_add_distrib, ← Finset.prod_pow_eq_pow_sum]
  simp_rw [hterm]
  have hprod : ∑ S : Finset V, ∏ v ∈ S, g v = ∏ v : V, (1 + g v) := by
    have h := Finset.prod_add g (fun _ : V => (1 : ℤ)) Finset.univ
    have h1 : ∏ v : V, (g v + 1) = ∏ v : V, (1 + g v) :=
      Finset.prod_congr rfl (fun v _ => add_comm _ _)
    simpa [Finset.powerset_univ, h1] using h.symm
  rw [hprod]
  by_cases hXY : X = Y
  · subst hXY
    simp only [↓reduceIte]
    have heach : ∀ v : V, 1 + g v = 2 := by
      intro v; dsimp only [g]; by_cases hv : v ∈ X <;> simp [hv]
    simp [heach]
  · simp only [hXY, ↓reduceIte]
    have hex : ∃ v : V, 1 + g v = 0 := by
      have hne : ∃ v : V, ¬ (v ∈ X ↔ v ∈ Y) := by
        by_contra hall; push_neg at hall; apply hXY; ext v; exact hall v
      rcases hne with ⟨v, hv⟩
      refine ⟨v, ?_⟩
      dsimp only [g]
      by_cases hx : v ∈ X <;> by_cases hy : v ∈ Y <;> simp_all
    rcases hex with ⟨v0, hv0⟩
    exact Finset.prod_eq_zero (Finset.mem_univ v0) hv0

lemma inverse_walsh {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (hcard : Fintype.card V = 2 * q) (w : Pairing V → ℤ) (Y : Finset V) (hY : Y.card % 2 = 0) :
    (2 : ℤ) ^ q * layerCount w Y =
      ∑ S ∈ Finset.univ.filter (fun S : Finset V => S.card = q),
        transCount w S * (-1 : ℤ) ^ (Y.card / 2 + (Y ∩ S).card) := by
  have hfull : ∑ S : Finset V, (2 : ℤ) ^ q * transCount w S * (-1 : ℤ) ^ (Y.card / 2 + (Y ∩ S).card) =
      (2 : ℤ) ^ (2 * q) * layerCount w Y := by
    have h1 : ∑ S : Finset V, (2 : ℤ) ^ q * transCount w S * (-1 : ℤ) ^ (Y.card / 2 + (Y ∩ S).card) =
        ∑ S : Finset V, (∑ X ∈ Finset.univ.filter (fun X : Finset V => X.card % 2 = 0),
          layerCount w X * (-1 : ℤ) ^ (X.card / 2 + (X ∩ S).card)) * (-1 : ℤ) ^ (Y.card / 2 + (Y ∩ S).card) := by
      refine Finset.sum_congr rfl (fun S _ => ?_)
      rw [← signed_walsh hcard w S]
    rw [h1]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have heach : ∀ X ∈ Finset.univ.filter (fun X : Finset V => X.card % 2 = 0),
        ∑ S : Finset V, layerCount w X * (-1 : ℤ) ^ (X.card / 2 + (X ∩ S).card) *
          (-1 : ℤ) ^ (Y.card / 2 + (Y ∩ S).card) =
        if X = Y then (2 : ℤ) ^ (2 * q) * layerCount w Y else 0 := by
      intro X _
      have hfac : ∀ S : Finset V,
          layerCount w X * (-1 : ℤ) ^ (X.card / 2 + (X ∩ S).card) * (-1 : ℤ) ^ (Y.card / 2 + (Y ∩ S).card) =
          (layerCount w X * (-1 : ℤ) ^ (X.card / 2 + Y.card / 2)) * (-1 : ℤ) ^ ((X ∩ S).card + (Y ∩ S).card) := by
        intro S
        rw [mul_assoc, mul_assoc, ← pow_add, ← pow_add]
        congr 2; ring
      simp_rw [hfac]
      rw [← Finset.mul_sum, walsh_orthogonality X Y, hcard]
      by_cases hXY : X = Y
      · subst hXY
        simp only [↓reduceIte]
        have hsq : (-1 : ℤ) ^ (X.card / 2 + X.card / 2) = 1 := by
          rw [show X.card / 2 + X.card / 2 = 2 * (X.card / 2) by ring, pow_mul]; norm_num
        rw [hsq]; ring
      · simp [hXY]
    rw [Finset.sum_congr rfl heach]
    simp [Finset.mem_filter, hY]
  have hzero : ∀ S : Finset V, S.card ≠ q → transCount w S = 0 := by
    intro S hSq
    dsimp only [transCount]
    refine Finset.sum_eq_zero (fun σ _ => ?_)
    have hnt : ¬ IsTransversal σ.1 S := fun h => hSq (transversal_card_eq hcard σ S h)
    simp [hnt]
  have hfilt : ∑ S : Finset V, (2 : ℤ) ^ q * transCount w S * (-1 : ℤ) ^ (Y.card / 2 + (Y ∩ S).card) =
      (2 : ℤ) ^ q * ∑ S ∈ Finset.univ.filter (fun S : Finset V => S.card = q),
        transCount w S * (-1 : ℤ) ^ (Y.card / 2 + (Y ∩ S).card) := by
    rw [Finset.mul_sum, ← Finset.sum_subset (Finset.filter_subset (fun S : Finset V => S.card = q) Finset.univ)]
    · refine Finset.sum_congr rfl (fun S _ => by ring)
    · intro S _ hS
      have hne : S.card ≠ q := by simpa using hS
      simp [hzero S hne]
  rw [hfilt] at hfull
  have hpow : (2 : ℤ) ^ (2 * q) = (2 : ℤ) ^ q * (2 : ℤ) ^ q := by
    rw [← pow_add, show q + q = 2 * q by ring]
  rw [hpow, mul_assoc] at hfull
  have hne : (2 : ℤ) ^ q ≠ 0 := by positivity
  exact mul_left_cancel₀ hne hfull.symm

lemma card_superset_respects {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (hcard : Fintype.card V = 2 * q) (σ : Pairing V) (j : ℕ) (hj : j ≤ q)
    (Y : Finset V) (hY : Y.card % 2 = 0) (hYle : Y.card ≤ q) (hYk : Y.card / 2 ≤ q - j) :
    ((Finset.univ.filter (fun X : Finset V => Respects σ.1 X ∧ X.card = 2 * j ∧ Y ⊆ X)).card : ℤ) =
      ∑ t ∈ Finset.range (Y.card / 2 + 1),
        ((q - Y.card).choose (q - j - t) : ℤ) *
          ((Finset.univ.filter (fun Z : Finset V => Respects σ.1 Z ∧ Z.card = 2 * t ∧ Z ⊆ Y)).card : ℤ) := by
  obtain ⟨e, he⟩ := exists_orbit_decomp hcard σ
  let mkSet : Finset (Fin q) → Finset V := fun I => (I ×ˢ (Finset.univ : Finset Bool)).image e
  have hmk_card : ∀ I, (mkSet I).card = 2 * I.card := fun I => by
    dsimp only [mkSet]; rw [Finset.card_image_of_injective _ e.injective, Finset.card_product]; simp [mul_comm]
  have hmk_inj : Function.Injective mkSet := fun I1 I2 heq => by
    ext i
    have hmem : e (i, false) ∈ mkSet I1 ↔ e (i, false) ∈ mkSet I2 := by rw [heq]
    simpa [mkSet, e.injective.eq_iff] using hmem
  have hmk_resp : ∀ I, Respects σ.1 (mkSet I) := fun I v hv => by
    simp only [mkSet, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true] at hv ⊢
    rcases hv with ⟨⟨i, b⟩, hi, rfl⟩; exact ⟨(i, !b), hi, (he i b).symm⟩
  let A : Finset (Fin q) := Finset.univ.filter (fun i => e (i, false) ∈ Y ∨ e (i, true) ∈ Y)
  let C : Finset (Fin q) := Finset.univ.filter (fun i => e (i, false) ∈ Y ∧ e (i, true) ∈ Y)
  have hCA : C ⊆ A := fun i hi => by
    simp only [C, A, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact Or.inl hi.1
  have hY_sum : A.card + C.card = Y.card := by
    have h1 : Y.card = ∑ i : Fin q, ((if e (i, false) ∈ Y then 1 else 0) + (if e (i, true) ∈ Y then 1 else 0)) := by
      have hbi : Y = (Finset.univ : Finset (Fin q)).biUnion
          (fun i => ({e (i, false), e (i, true)} : Finset V) ∩ Y) := by
        ext v
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hv
          rcases h : e.symm v with ⟨i, b⟩
          have hv' : v = e (i, b) := by have := e.apply_symm_apply v; rw [h] at this; exact this.symm
          exact ⟨i, by cases b <;> simp [hv'], hv⟩
        · rintro ⟨_, _, hv⟩; exact hv
      have hdisj : ((Finset.univ : Finset (Fin q)) : Set (Fin q)).PairwiseDisjoint
          (fun i => ({e (i, false), e (i, true)} : Finset V) ∩ Y) := by
        intro i1 _ i2 _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro v h1 h2
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1.1 with rfl | rfl <;> rcases h2.1 with h | h <;>
          exact hne (congrArg Prod.fst (e.injective h))
      rw [hbi, Finset.card_biUnion hdisj]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hne01 : e (i, false) ≠ e (i, true) := fun h => by
        have := congrArg Prod.snd (e.injective h); cases this
      by_cases h0 : e (i, false) ∈ Y <;> by_cases h1 : e (i, true) ∈ Y
      · have : ({e (i, false), e (i, true)} : Finset V) ∩ Y = {e (i, false), e (i, true)} := by
          ext v; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun h => h.1, fun h => ⟨h, by rcases h with rfl | rfl <;> assumption⟩⟩
        rw [this, Finset.card_pair hne01]; simp [h0, h1]
      · have : ({e (i, false), e (i, true)} : Finset V) ∩ Y = {e (i, false)} := by
          ext v; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hv⟩
            · rfl
            · exact absurd hv h1
          · rintro rfl; exact ⟨Or.inl rfl, h0⟩
        rw [this]; simp [h0, h1]
      · have : ({e (i, false), e (i, true)} : Finset V) ∩ Y = {e (i, true)} := by
          ext v; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hv⟩
            · exact absurd hv h0
            · rfl
          · rintro rfl; exact ⟨Or.inr rfl, h1⟩
        rw [this]; simp [h0, h1]
      · have : ({e (i, false), e (i, true)} : Finset V) ∩ Y = ∅ := by
          ext v; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false]
          rintro ⟨rfl | rfl, hv⟩
          · exact h0 hv
          · exact h1 hv
        rw [this]; simp [h0, h1]
    rw [h1]
    have hA : A.card = ∑ i : Fin q, if (e (i, false) ∈ Y ∨ e (i, true) ∈ Y) then 1 else 0 := by
      dsimp only [A]; rw [Finset.card_filter]
    have hC : C.card = ∑ i : Fin q, if (e (i, false) ∈ Y ∧ e (i, true) ∈ Y) then 1 else 0 := by
      dsimp only [C]; rw [Finset.card_filter]
    rw [hA, hC, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases h0 : e (i, false) ∈ Y <;> by_cases h1 : e (i, true) ∈ Y <;> simp [h0, h1]
  have hLHS : (Finset.univ.filter (fun X : Finset V => Respects σ.1 X ∧ X.card = 2 * j ∧ Y ⊆ X)).card =
      (q - A.card).choose (q - j) := by
    have hEq : Finset.univ.filter (fun X : Finset V => Respects σ.1 X ∧ X.card = 2 * j ∧ Y ⊆ X) =
        (Finset.powersetCard (q - j) (Finset.univ \ A)).image (fun D => mkSet (Finset.univ \ D)) := by
      ext X
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_powersetCard]
      constructor
      · rintro ⟨hR, hXc, hYX⟩
        let I : Finset (Fin q) := Finset.univ.filter (fun i => e (i, false) ∈ X)
        have hXI : mkSet I = X := by
          ext v
          simp only [mkSet, I, Finset.mem_image, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
            true_and, and_true]
          constructor
          · rintro ⟨⟨i, b⟩, hi, rfl⟩
            cases b with
            | false => exact hi
            | true => simpa [he i false] using hR _ hi
          · intro hv
            refine ⟨e.symm v, ?_, e.apply_symm_apply v⟩
            rcases h : e.symm v with ⟨i, b⟩
            have hv' : e (i, b) ∈ X := by
              have := e.apply_symm_apply v; rw [h] at this; rw [this]; exact hv
            cases b with
            | false => exact hv'
            | true => simpa [he i true] using hR _ hv'
        have hIc : I.card = j := by have := hmk_card I; rw [hXI, hXc] at this; omega
        have hAI : A ⊆ I := by
          intro i hi
          simp only [A, I, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          rcases hi with h0 | h1
          · exact hYX h0
          · simpa [he i true] using hR _ (hYX h1)
        refine ⟨Finset.univ \ I, ⟨?_, ?_⟩, ?_⟩
        · intro i hi
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hi ⊢
          exact fun hA => hi (hAI hA)
        · rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin, hIc]
        · have : Finset.univ \ (Finset.univ \ I) = I := by ext i; simp
          rw [this, hXI]
      · rintro ⟨D, ⟨hDA, hDc⟩, rfl⟩
        refine ⟨hmk_resp _, ?_, ?_⟩
        · rw [hmk_card, Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ, Fintype.card_fin, hDc]
          omega
        · intro v hvY
          rcases h : e.symm v with ⟨i, b⟩
          have hv' : v = e (i, b) := by have := e.apply_symm_apply v; rw [h] at this; exact this.symm
          subst hv'
          have hiA : i ∈ A := by
            simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
            cases b <;> simp [hvY]
          have hiD : i ∉ D := fun h => (Finset.mem_sdiff.mp (hDA h)).2 hiA
          simp only [mkSet, Finset.mem_image, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ, true_and, and_true]
          exact ⟨(i, b), hiD, rfl⟩
    have hinjD : Function.Injective (fun D : Finset (Fin q) => mkSet (Finset.univ \ D)) := by
      intro D1 D2 heq
      have h1 := hmk_inj heq
      ext i
      have : i ∈ Finset.univ \ D1 ↔ i ∈ Finset.univ \ D2 := by rw [h1]
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at this
      exact not_iff_not.mp this
    rw [hEq, Finset.card_image_of_injective _ hinjD, Finset.card_powersetCard,
      Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin]
  have hZcard : ∀ t : ℕ,
      (Finset.univ.filter (fun Z : Finset V => Respects σ.1 Z ∧ Z.card = 2 * t ∧ Z ⊆ Y)).card = C.card.choose t := by
    intro t
    have hEq : Finset.univ.filter (fun Z : Finset V => Respects σ.1 Z ∧ Z.card = 2 * t ∧ Z ⊆ Y) =
        (Finset.powersetCard t C).image mkSet := by
      ext Z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_powersetCard]
      constructor
      · rintro ⟨hR, hZc, hZY⟩
        let I : Finset (Fin q) := Finset.univ.filter (fun i => e (i, false) ∈ Z)
        have hZI : mkSet I = Z := by
          ext v
          simp only [mkSet, I, Finset.mem_image, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
            true_and, and_true]
          constructor
          · rintro ⟨⟨i, b⟩, hi, rfl⟩
            cases b with
            | false => exact hi
            | true => simpa [he i false] using hR _ hi
          · intro hv
            refine ⟨e.symm v, ?_, e.apply_symm_apply v⟩
            rcases h : e.symm v with ⟨i, b⟩
            have hv' : e (i, b) ∈ Z := by
              have := e.apply_symm_apply v; rw [h] at this; rw [this]; exact hv
            cases b with
            | false => exact hv'
            | true => simpa [he i true] using hR _ hv'
        have hIc : I.card = t := by have := hmk_card I; rw [hZI, hZc] at this; omega
        have hIC : I ⊆ C := by
          intro i hi
          simp only [I, C, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact ⟨hZY hi, hZY (by simpa [he i false] using hR _ hi)⟩
        exact ⟨I, ⟨hIC, hIc⟩, hZI⟩
      · rintro ⟨I, ⟨hIC, hIc⟩, rfl⟩
        refine ⟨hmk_resp I, by rw [hmk_card I, hIc], ?_⟩
        intro v hv
        simp only [mkSet, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true] at hv
        rcases hv with ⟨⟨i, b⟩, hi, rfl⟩
        have hCmem := (Finset.mem_filter.mp (hIC hi)).2
        cases b <;> simp [hCmem]
    rw [hEq, Finset.card_image_of_injective _ hmk_inj, Finset.card_powersetCard]
  rw [hLHS]
  simp_rw [hZcard]
  norm_cast
  have hqA : q - A.card = (q - Y.card) + C.card := by
    have hAle : A.card ≤ q := by
      have := Finset.card_le_univ A; simp at this; exact this
    omega
  rw [hqA, Nat.add_choose_eq]
  have hCle : C.card ≤ Y.card / 2 := by
    have hle : C.card ≤ A.card := Finset.card_le_card hCA
    omega
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (q - Y.card).choose a * C.card.choose b)]
  have hcomm : ∑ k ∈ Finset.range (q - j + 1), (q - Y.card).choose k * C.card.choose (q - j - k) =
      ∑ t ∈ Finset.range (q - j + 1), (q - Y.card).choose (q - j - t) * C.card.choose t := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl (fun t ht => ?_)
    have hlt : t < q - j + 1 := Finset.mem_range.mp ht
    have hsub : q - j - (q - j - t) = t := by omega
    simp [hsub]
  rw [hcomm]
  rw [← Finset.sum_subset (Finset.range_mono (by omega : Y.card / 2 + 1 ≤ q - j + 1))]
  intro t ht hnot
  have ht1 : Y.card / 2 < t := by simp only [Finset.mem_range] at ht hnot; omega
  rw [Nat.choose_eq_zero_of_lt (by omega : C.card < t), mul_zero]

lemma layer_uniform_of_middle {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (hcard : Fintype.card V = 2 * q) (w : Pairing V → ℤ) (b : ℤ)
    (hmid : ∀ X : Finset V, X.card = 2 * (q / 2) → layerCount w X = b) :
    ∀ k : ℕ, ∃ c : ℤ, ∀ Y : Finset V, Y.card = 2 * k → layerCount w Y = c := by
  set j := q / 2
  have hlow : ∀ k : ℕ, k ≤ j → ∃ c : ℤ, ∀ Y : Finset V, Y.card = 2 * k → layerCount w Y = c := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hkj
      by_cases hkeq : k = j
      · subst hkeq; exact ⟨b, hmid⟩
      · have hklt : k < j := by omega
        have hprev : ∀ t < k, ∃ c : ℤ, ∀ Z : Finset V, Z.card = 2 * t → layerCount w Z = c :=
          fun t ht => ih t ht (by omega)
        choose prevC hprevC using hprev
        have hcoeff_pos : 0 < (q - 2 * k).choose (q - j - k) := Nat.choose_pos (by omega)
        have hYeq : ∀ Y : Finset V, Y.card = 2 * k →
            ((q - 2 * k).choose (q - j - k) : ℤ) * layerCount w Y =
              ((2 * q - 2 * k).choose (2 * j - 2 * k) : ℤ) * b -
              ∑ t ∈ Finset.range k,
                ((q - 2 * k).choose (q - j - t) : ℤ) * (((2 * k).choose (2 * t) : ℤ) *
                  if h : t < k then prevC t h else 0) := by
          intro Y hYc
          have hL1 : ∑ X ∈ Finset.univ.filter (fun X : Finset V => X.card = 2 * j ∧ Y ⊆ X), layerCount w X =
              ((2 * q - 2 * k).choose (2 * j - 2 * k) : ℤ) * b := by
            have hcongr : ∑ X ∈ Finset.univ.filter (fun X : Finset V => X.card = 2 * j ∧ Y ⊆ X), layerCount w X =
                ∑ _X ∈ Finset.univ.filter (fun X : Finset V => X.card = 2 * j ∧ Y ⊆ X), b :=
              Finset.sum_congr rfl (fun X hX => hmid X (Finset.mem_filter.mp hX).2.1)
            rw [hcongr, Finset.sum_const, nsmul_eq_mul]
            congr 1
            have hbij : Finset.univ.filter (fun X : Finset V => X.card = 2 * j ∧ Y ⊆ X) =
                (Finset.powersetCard (2 * j - 2 * k) (Finset.univ \ Y)).image (fun D => Y ∪ D) := by
              ext X
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_powersetCard]
              constructor
              · rintro ⟨hXc, hYX⟩
                refine ⟨X \ Y, ⟨fun v hv => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hv).2⟩, ?_⟩,
                  Finset.union_sdiff_of_subset hYX⟩
                rw [Finset.card_sdiff_of_subset hYX, hXc, hYc]
              · rintro ⟨D, ⟨hDY, hDc⟩, rfl⟩
                have hdisj : Disjoint Y D := by
                  rw [Finset.disjoint_right]; intro v hvD; exact (Finset.mem_sdiff.mp (hDY hvD)).2
                refine ⟨?_, Finset.subset_union_left⟩
                rw [Finset.card_union_of_disjoint hdisj, hYc, hDc]; omega
            have hinj : Set.InjOn (fun D : Finset V => Y ∪ D)
                (Finset.powersetCard (2 * j - 2 * k) (Finset.univ \ Y) : Set (Finset V)) := by
              intro D1 hD1 D2 hD2 heq
              have hdisj1 : Disjoint Y D1 := by
                rw [Finset.disjoint_right]; intro v hv; exact (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hD1).1 hv)).2
              have hdisj2 : Disjoint Y D2 := by
                rw [Finset.disjoint_right]; intro v hv; exact (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hD2).1 hv)).2
              dsimp only at heq
              calc D1 = (Y ∪ D1) \ Y := (Finset.union_sdiff_cancel_left hdisj1).symm
                _ = (Y ∪ D2) \ Y := by rw [heq]
                _ = D2 := Finset.union_sdiff_cancel_left hdisj2
            rw [hbij, Finset.card_image_of_injOn hinj, Finset.card_powersetCard,
              Finset.card_sdiff_of_subset (Finset.subset_univ Y), Finset.card_univ, hcard, hYc]
          have hL2 : ∑ X ∈ Finset.univ.filter (fun X : Finset V => X.card = 2 * j ∧ Y ⊆ X), layerCount w X =
              ∑ t ∈ Finset.range (k + 1),
                ((q - 2 * k).choose (q - j - t) : ℤ) *
                  ∑ Z ∈ Finset.univ.filter (fun Z : Finset V => Z.card = 2 * t ∧ Z ⊆ Y), layerCount w Z := by
            have hswap : ∑ X ∈ Finset.univ.filter (fun X : Finset V => X.card = 2 * j ∧ Y ⊆ X), layerCount w X =
                ∑ σ : Pairing V, w σ *
                  ((Finset.univ.filter (fun X : Finset V => Respects σ.1 X ∧ X.card = 2 * j ∧ Y ⊆ X)).card : ℤ) := by
              dsimp only [layerCount]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun σ _ => ?_)
              rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_filter, nsmul_eq_mul, mul_comm]
              congr 1; congr 1; congr 1; ext X; simp [and_comm, and_left_comm]
            rw [hswap]
            have hcard_each : ∀ σ : Pairing V,
                ((Finset.univ.filter (fun X : Finset V => Respects σ.1 X ∧ X.card = 2 * j ∧ Y ⊆ X)).card : ℤ) =
                ∑ t ∈ Finset.range (k + 1),
                  ((q - 2 * k).choose (q - j - t) : ℤ) *
                    ((Finset.univ.filter (fun Z : Finset V => Respects σ.1 Z ∧ Z.card = 2 * t ∧ Z ⊆ Y)).card : ℤ) := by
              intro σ
              have h1 := card_superset_respects hcard σ j (by omega) Y (by omega) (by omega) (by omega)
              simpa [hYc] using h1
            simp_rw [hcard_each, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun t _ => ?_)
            have hpull : ∑ σ : Pairing V, w σ * (((q - 2 * k).choose (q - j - t) : ℤ) *
                ((Finset.univ.filter (fun Z : Finset V => Respects σ.1 Z ∧ Z.card = 2 * t ∧ Z ⊆ Y)).card : ℤ)) =
                ((q - 2 * k).choose (q - j - t) : ℤ) *
                ∑ σ : Pairing V, w σ *
                  ((Finset.univ.filter (fun Z : Finset V => Respects σ.1 Z ∧ Z.card = 2 * t ∧ Z ⊆ Y)).card : ℤ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun σ _ => by ring)
            rw [hpull, ← Finset.mul_sum]
            congr 1
            dsimp only [layerCount]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun σ _ => ?_)
            rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_filter, nsmul_eq_mul, mul_comm]
            congr 1; congr 1; congr 1; ext Z; simp [and_comm, and_left_comm]
          rw [Finset.sum_range_succ] at hL2
          have htop : Finset.univ.filter (fun Z : Finset V => Z.card = 2 * k ∧ Z ⊆ Y) = {Y} := by
            ext Z
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun ⟨hZc, hZY⟩ => Finset.eq_of_subset_of_card_le hZY (by rw [hYc, hZc]),
              fun h => by rw [h]; exact ⟨hYc, subset_refl Y⟩⟩
          rw [htop, Finset.sum_singleton] at hL2
          have hlow_sum : ∑ t ∈ Finset.range k, ((q - 2 * k).choose (q - j - t) : ℤ) *
              ∑ Z ∈ Finset.univ.filter (fun Z : Finset V => Z.card = 2 * t ∧ Z ⊆ Y), layerCount w Z =
              ∑ t ∈ Finset.range k, ((q - 2 * k).choose (q - j - t) : ℤ) *
                (((2 * k).choose (2 * t) : ℤ) * if h : t < k then prevC t h else 0) := by
            refine Finset.sum_congr rfl (fun t ht => ?_)
            have htk : t < k := Finset.mem_range.mp ht
            simp only [htk, ↓reduceDIte]
            congr 1
            have hcongr : ∑ Z ∈ Finset.univ.filter (fun Z : Finset V => Z.card = 2 * t ∧ Z ⊆ Y), layerCount w Z =
                ∑ _Z ∈ Finset.univ.filter (fun Z : Finset V => Z.card = 2 * t ∧ Z ⊆ Y), prevC t htk :=
              Finset.sum_congr rfl (fun Z hZ => hprevC t htk Z (Finset.mem_filter.mp hZ).2.1)
            rw [hcongr, Finset.sum_const, nsmul_eq_mul]
            congr 1
            have hEq : Finset.univ.filter (fun Z : Finset V => Z.card = 2 * t ∧ Z ⊆ Y) =
                Finset.powersetCard (2 * t) Y := by
              ext Z; simp [Finset.mem_powersetCard, and_comm]
            rw [hEq, Finset.card_powersetCard, hYc]
          rw [hlow_sum] at hL2
          linarith [hL1, hL2]
        by_cases hex : ∃ Y0 : Finset V, Y0.card = 2 * k
        · rcases hex with ⟨Y0, hY0⟩
          refine ⟨layerCount w Y0, fun Y hYc => ?_⟩
          have h1 := hYeq Y hYc
          have h2 := hYeq Y0 hY0
          have hne : ((q - 2 * k).choose (q - j - k) : ℤ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hcoeff_pos
          exact mul_left_cancel₀ hne (h1.trans h2.symm)
        · exact ⟨0, fun Y hYc => absurd ⟨Y, hYc⟩ hex⟩
  intro k
  by_cases hkj : k ≤ j
  · exact hlow k hkj
  · by_cases hkq : k ≤ q
    · have hsub_le : q - k ≤ j := by omega
      obtain ⟨c, hc⟩ := hlow (q - k) hsub_le
      refine ⟨c, fun Y hYc => ?_⟩
      rw [← layerCount_compl]
      apply hc
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ Y), Finset.card_univ, hcard, hYc]
      omega
    · refine ⟨0, fun Y hYc => ?_⟩
      have hle : Y.card ≤ 2 * q := by rw [← hcard]; exact Finset.card_le_univ Y
      omega

lemma sum_sign_inter_eq_of_card_eq {V : Type*} [Fintype V] [DecidableEq V]
    (a b : ℕ) (S1 S2 : Finset V) (hS1 : S1.card = a) (hS2 : S2.card = a) :
    ∑ X ∈ Finset.univ.filter (fun X : Finset V => X.card = b), (-1 : ℤ) ^ (X ∩ S1).card =
      ∑ X ∈ Finset.univ.filter (fun X : Finset V => X.card = b), (-1 : ℤ) ^ (X ∩ S2).card := by
  have h1c : (Finset.univ \ S1).card = (Finset.univ \ S2).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S1), Finset.card_sdiff_of_subset (Finset.subset_univ S2),
      hS1, hS2]
  let e1 : ↥S1 ≃ ↥S2 := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hS1, hS2])
  let e2 : ↥(Finset.univ \ S1) ≃ ↥(Finset.univ \ S2) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, h1c])
  let π : Equiv.Perm V :=
    { toFun := fun v => if h : v ∈ S1 then (e1 ⟨v, h⟩).val
        else (e2 ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩).val
      invFun := fun v => if h : v ∈ S2 then (e1.symm ⟨v, h⟩).val
        else (e2.symm ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩).val
      left_inv := fun v => by
        by_cases hv : v ∈ S1
        · simp only [hv, ↓reduceDIte, (e1 ⟨v, hv⟩).2, Subtype.coe_eta, Equiv.symm_apply_apply]
        · simp only [hv, ↓reduceDIte]
          have hns : (e2 ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩⟩).val ∉ S2 :=
            (Finset.mem_sdiff.mp (e2 ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩⟩).2).2
          simp only [hns, ↓reduceDIte]
          have hsub : (⟨(e2 ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩⟩).val,
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hns⟩⟩ : ↥(Finset.univ \ S2)) =
              e2 ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩⟩ := Subtype.ext rfl
          rw [hsub, Equiv.symm_apply_apply]
      right_inv := fun v => by
        by_cases hv : v ∈ S2
        · simp only [hv, ↓reduceDIte, (e1.symm ⟨v, hv⟩).2, Subtype.coe_eta, Equiv.apply_symm_apply]
        · simp only [hv, ↓reduceDIte]
          have hns : (e2.symm ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩⟩).val ∉ S1 :=
            (Finset.mem_sdiff.mp (e2.symm ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩⟩).2).2
          simp only [hns, ↓reduceDIte]
          have hsub : (⟨(e2.symm ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩⟩).val,
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hns⟩⟩ : ↥(Finset.univ \ S1)) =
              e2.symm ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩⟩ := Subtype.ext rfl
          rw [hsub, Equiv.apply_symm_apply] }
  have hπS : S1.image π = S2 := by
    ext v
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩; simp [π, hu]
    · intro hv
      refine ⟨(e1.symm ⟨v, hv⟩).val, (e1.symm ⟨v, hv⟩).2, ?_⟩
      simp [π, (e1.symm ⟨v, hv⟩).2]
  refine Finset.sum_bij (fun X _ => X.image π) ?_ ?_ ?_ ?_
  · intro X hX
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hX ⊢
    rw [Finset.card_image_of_injective _ π.injective, hX]
  · intro X1 _ X2 _ heq
    ext v
    have : π v ∈ X1.image π ↔ π v ∈ X2.image π := by rw [heq]
    simpa [Finset.mem_image, π.injective.eq_iff] using this
  · intro Y hY
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hY
    refine ⟨Y.image π.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [Finset.card_image_of_injective _ π.symm.injective, hY]⟩, ?_⟩
    ext v; simp [Finset.mem_image]
  · intro X _
    congr 1
    have hinter : X.image π ∩ S2 = (X ∩ S1).image π := by
      rw [← hπS, Finset.image_inter _ _ π.injective]
    rw [hinter, Finset.card_image_of_injective _ π.injective]

lemma trans_uniform_of_layer_uniform {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (hcard : Fintype.card V = 2 * q) (w : Pairing V → ℤ)
    (hunif : ∀ k : ℕ, ∃ c : ℤ, ∀ X : Finset V, X.card = 2 * k → layerCount w X = c) :
    ∃ T : ℤ, ∀ S : Finset V, S.card = q → transCount w S = T := by
  choose c hc using hunif
  have hS_eq : ∀ S1 S2 : Finset V, S1.card = q → S2.card = q → transCount w S1 = transCount w S2 := by
    intro S1 S2 hS1 hS2
    have h1 := signed_walsh hcard w S1
    have h2 := signed_walsh hcard w S2
    have hpart : ∀ S : Finset V,
        ∑ X ∈ Finset.univ.filter (fun X : Finset V => X.card % 2 = 0),
          layerCount w X * (-1 : ℤ) ^ (X.card / 2 + (X ∩ S).card) =
        ∑ k ∈ Finset.range (q + 1),
          (c k * (-1 : ℤ) ^ k) *
            ∑ X ∈ Finset.univ.filter (fun X : Finset V => X.card = 2 * k), (-1 : ℤ) ^ (X ∩ S).card := by
      intro S
      have hbi : Finset.univ.filter (fun X : Finset V => X.card % 2 = 0) =
          (Finset.range (q + 1)).biUnion (fun k => Finset.univ.filter (fun X : Finset V => X.card = 2 * k)) := by
        ext X
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
        constructor
        · intro hev
          have hle : X.card ≤ 2 * q := by rw [← hcard]; exact Finset.card_le_univ X
          exact ⟨X.card / 2, by omega, by omega⟩
        · rintro ⟨k, _, hXc⟩; omega
      have hdisj : (Finset.range (q + 1) : Set ℕ).PairwiseDisjoint
          (fun k => Finset.univ.filter (fun X : Finset V => X.card = 2 * k)) := by
        intro k1 _ k2 _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro X h1 h2
        have e1 := (Finset.mem_filter.mp h1).2
        have e2 := (Finset.mem_filter.mp h2).2
        omega
      rw [hbi, Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun X hX => ?_)
      have hXc := (Finset.mem_filter.mp hX).2
      rw [hc k X hXc, hXc, Nat.mul_div_cancel_left k (by norm_num : 0 < 2), pow_add, mul_assoc]
    rw [hpart S1] at h1
    rw [hpart S2] at h2
    have hsum_eq : ∑ k ∈ Finset.range (q + 1), (c k * (-1 : ℤ) ^ k) *
          ∑ X ∈ Finset.univ.filter (fun X : Finset V => X.card = 2 * k), (-1 : ℤ) ^ (X ∩ S1).card =
        ∑ k ∈ Finset.range (q + 1), (c k * (-1 : ℤ) ^ k) *
          ∑ X ∈ Finset.univ.filter (fun X : Finset V => X.card = 2 * k), (-1 : ℤ) ^ (X ∩ S2).card := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [sum_sign_inter_eq_of_card_eq q (2 * k) S1 S2 hS1 hS2]
    have hne : (2 : ℤ) ^ q ≠ 0 := by positivity
    exact mul_left_cancel₀ hne (h1.symm.trans (hsum_eq.trans h2))
  by_cases hex : ∃ S0 : Finset V, S0.card = q
  · rcases hex with ⟨S0, hS0⟩
    exact ⟨transCount w S0, fun S hS => hS_eq S S0 hS hS0⟩
  · exact ⟨0, fun S hS => absurd ⟨S, hS⟩ hex⟩

lemma layer_uniform_of_trans_uniform {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (hcard : Fintype.card V = 2 * q) (w : Pairing V → ℤ) (T : ℤ)
    (hunif : ∀ S : Finset V, S.card = q → transCount w S = T) :
    ∀ k : ℕ, ∃ c : ℤ, ∀ Y : Finset V, Y.card = 2 * k → layerCount w Y = c := by
  intro k
  by_cases hex : ∃ Y0 : Finset V, Y0.card = 2 * k
  · rcases hex with ⟨Y0, hY0⟩
    refine ⟨layerCount w Y0, fun Y hYc => ?_⟩
    have h1 := inverse_walsh hcard w Y (by omega)
    have h2 := inverse_walsh hcard w Y0 (by omega)
    have hsim : ∀ Z : Finset V, Z.card = 2 * k →
        ∑ S ∈ Finset.univ.filter (fun S : Finset V => S.card = q),
          transCount w S * (-1 : ℤ) ^ (Z.card / 2 + (Z ∩ S).card) =
        (T * (-1 : ℤ) ^ k) *
          ∑ S ∈ Finset.univ.filter (fun S : Finset V => S.card = q), (-1 : ℤ) ^ (S ∩ Z).card := by
      intro Z hZc
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun S hS => ?_)
      rw [hunif S (Finset.mem_filter.mp hS).2, hZc, Nat.mul_div_cancel_left k (by norm_num : 0 < 2),
        pow_add, mul_assoc, Finset.inter_comm]
    rw [hsim Y hYc] at h1
    rw [hsim Y0 hY0] at h2
    have hsum_eq := sum_sign_inter_eq_of_card_eq (2 * k) q Y Y0 hYc hY0
    have hne : (2 : ℤ) ^ q ≠ 0 := by positivity
    exact mul_left_cancel₀ hne (h1.trans (by rw [hsum_eq]; exact h2.symm))
  · exact ⟨0, fun Y hYc => absurd ⟨Y, hYc⟩ hex⟩

end LayerUniformAndWalsh

section TriangleIsolation

def extendPair1 {m : ℕ} (σ : Pairing (Fin (2 * m))) : Pairing (Fin (2 * (m + 1))) :=
  ⟨fun x =>
    if h : x.val < 2 * m then ⟨(σ.1 ⟨x.val, h⟩).val, by have := (σ.1 ⟨x.val, h⟩).isLt; omega⟩
    else if x.val = 2 * m then ⟨2 * m + 1, by omega⟩
    else ⟨2 * m, by omega⟩,
    by
      refine ⟨?_, ?_⟩
      · intro x
        have hx := x.isLt
        by_cases h : x.val < 2 * m
        · simp only [h, ↓reduceDIte]
          have hlt : (σ.1 ⟨x.val, h⟩).val < 2 * m := (σ.1 ⟨x.val, h⟩).isLt
          simp only [hlt, ↓reduceDIte]
          apply Fin.ext
          exact congrArg (fun z : Fin (2 * m) => z.val) (σ.2.1 ⟨x.val, h⟩)
        · simp only [h, ↓reduceDIte]
          by_cases h1 : x.val = 2 * m
          · simp only [h1, ↓reduceIte, show ¬ 2 * m + 1 < 2 * m by omega, show 2 * m + 1 ≠ 2 * m by omega, ↓reduceDIte]
            exact Fin.ext h1.symm
          · have h2 : x.val = 2 * m + 1 := by omega
            simp only [h1, ↓reduceIte, show ¬ 2 * m < 2 * m by omega, ↓reduceDIte]
            exact Fin.ext h2.symm
      · intro x heq
        have hx := x.isLt
        by_cases h : x.val < 2 * m
        · simp only [h, ↓reduceDIte] at heq
          exact σ.2.2 ⟨x.val, h⟩ (Fin.ext (by simpa using congrArg Fin.val heq))
        · simp only [h, ↓reduceDIte] at heq
          by_cases h1 : x.val = 2 * m
          · simp only [h1, ↓reduceIte] at heq
            have hval := congrArg Fin.val heq; simp only at hval; omega
          · simp only [h1, ↓reduceIte] at heq
            have hval := congrArg Fin.val heq; simp only at hval; omega⟩

def extendPair2 {m : ℕ} (hm : 1 ≤ m) (σ : Pairing (Fin (2 * m))) : Pairing (Fin (2 * (m + 1))) :=
  let v0 : Fin (2 * m) := σ.1 ⟨0, by omega⟩
  ⟨fun x =>
    if x.val = 0 then ⟨2 * m + 1, by omega⟩
    else if x.val = 2 * m + 1 then ⟨0, by omega⟩
    else if x.val = v0.val then ⟨2 * m, by omega⟩
    else if x.val = 2 * m then ⟨v0.val, by have := v0.isLt; omega⟩
    else if h : x.val < 2 * m then ⟨(σ.1 ⟨x.val, h⟩).val, by have := (σ.1 ⟨x.val, h⟩).isLt; omega⟩
    else x,
    by
      have hv0_ne0 : v0.val ≠ 0 := fun h => σ.2.2 ⟨0, by omega⟩ (Fin.ext h)
      have hv0_lt : v0.val < 2 * m := v0.isLt
      refine ⟨?_, ?_⟩
      · intro x
        dsimp only
        have hx := x.isLt
        by_cases h0 : x.val = 0
        · rw [if_pos h0]; dsimp only
          rw [if_neg (by omega), if_pos rfl]; apply Fin.ext; exact h0.symm
        · by_cases h1 : x.val = 2 * m + 1
          · rw [if_neg h0, if_pos h1]; dsimp only
            rw [if_pos rfl]; apply Fin.ext; exact h1.symm
          · by_cases h2 : x.val = v0.val
            · rw [if_neg h0, if_neg h1, if_pos h2]; dsimp only
              rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
              apply Fin.ext; exact h2.symm
            · by_cases h3 : x.val = 2 * m
              · rw [if_neg h0, if_neg h1, if_neg h2, if_pos h3]; dsimp only
                rw [if_neg hv0_ne0, if_neg (by omega), if_pos rfl]
                apply Fin.ext; exact h3.symm
              · have hlt : x.val < 2 * m := by omega
                rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, dif_pos hlt]; dsimp only
                have hne0 : (σ.1 ⟨x.val, hlt⟩).val ≠ 0 := by
                  intro h
                  have h1' : σ.1 ⟨x.val, hlt⟩ = ⟨0, by omega⟩ := Fin.ext h
                  have h2' := congrArg σ.1 h1'
                  rw [σ.2.1] at h2'
                  exact h2 (congrArg Fin.val h2')
                have hnev : (σ.1 ⟨x.val, hlt⟩).val ≠ v0.val := by
                  intro h
                  have h1' : σ.1 ⟨x.val, hlt⟩ = σ.1 ⟨0, by omega⟩ := Fin.ext h
                  exact h0 (congrArg Fin.val (isPairing_inj σ.2 h1'))
                have hslt : (σ.1 ⟨x.val, hlt⟩).val < 2 * m := (σ.1 ⟨x.val, hlt⟩).isLt
                rw [if_neg hne0, if_neg (by omega), if_neg hnev, if_neg (by omega), dif_pos hslt]
                apply Fin.ext
                exact congrArg (fun z : Fin (2 * m) => z.val) (σ.2.1 ⟨x.val, hlt⟩)
      · intro x heq
        dsimp only at heq
        have hx := x.isLt
        by_cases h0 : x.val = 0
        · rw [if_pos h0] at heq; have hval := congrArg Fin.val heq; dsimp only at hval; omega
        · by_cases h1 : x.val = 2 * m + 1
          · rw [if_neg h0, if_pos h1] at heq; have hval := congrArg Fin.val heq; dsimp only at hval; omega
          · by_cases h2 : x.val = v0.val
            · rw [if_neg h0, if_neg h1, if_pos h2] at heq; have hval := congrArg Fin.val heq; dsimp only at hval; omega
            · by_cases h3 : x.val = 2 * m
              · rw [if_neg h0, if_neg h1, if_neg h2, if_pos h3] at heq; have hval := congrArg Fin.val heq; dsimp only at hval; omega
              · have hlt : x.val < 2 * m := by omega
                rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, dif_pos hlt] at heq
                exact σ.2.2 ⟨x.val, hlt⟩ (Fin.ext (by simpa using congrArg Fin.val heq))⟩

def extendPair3 {m : ℕ} (hm : 1 ≤ m) (σ : Pairing (Fin (2 * m))) : Pairing (Fin (2 * (m + 1))) :=
  let v0 : Fin (2 * m) := σ.1 ⟨0, by omega⟩
  ⟨fun x =>
    if x.val = 0 then ⟨2 * m, by omega⟩
    else if x.val = 2 * m then ⟨0, by omega⟩
    else if x.val = v0.val then ⟨2 * m + 1, by omega⟩
    else if x.val = 2 * m + 1 then ⟨v0.val, by have := v0.isLt; omega⟩
    else if h : x.val < 2 * m then ⟨(σ.1 ⟨x.val, h⟩).val, by have := (σ.1 ⟨x.val, h⟩).isLt; omega⟩
    else x,
    by
      have hv0_ne0 : v0.val ≠ 0 := fun h => σ.2.2 ⟨0, by omega⟩ (Fin.ext h)
      have hv0_lt : v0.val < 2 * m := v0.isLt
      refine ⟨?_, ?_⟩
      · intro x
        dsimp only
        have hx := x.isLt
        by_cases h0 : x.val = 0
        · rw [if_pos h0]; dsimp only
          rw [if_neg (by omega), if_pos rfl]; apply Fin.ext; exact h0.symm
        · by_cases h1 : x.val = 2 * m
          · rw [if_neg h0, if_pos h1]; dsimp only
            rw [if_pos rfl]; apply Fin.ext; exact h1.symm
          · by_cases h2 : x.val = v0.val
            · rw [if_neg h0, if_neg h1, if_pos h2]; dsimp only
              rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
              apply Fin.ext; exact h2.symm
            · by_cases h3 : x.val = 2 * m + 1
              · rw [if_neg h0, if_neg h1, if_neg h2, if_pos h3]; dsimp only
                rw [if_neg hv0_ne0, if_neg (by omega), if_pos rfl]
                apply Fin.ext; exact h3.symm
              · have hlt : x.val < 2 * m := by omega
                rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, dif_pos hlt]; dsimp only
                have hne0 : (σ.1 ⟨x.val, hlt⟩).val ≠ 0 := by
                  intro h
                  have h1' : σ.1 ⟨x.val, hlt⟩ = ⟨0, by omega⟩ := Fin.ext h
                  have h2' := congrArg σ.1 h1'
                  rw [σ.2.1] at h2'
                  exact h2 (congrArg Fin.val h2')
                have hnev : (σ.1 ⟨x.val, hlt⟩).val ≠ v0.val := by
                  intro h
                  have h1' : σ.1 ⟨x.val, hlt⟩ = σ.1 ⟨0, by omega⟩ := Fin.ext h
                  exact h0 (congrArg Fin.val (isPairing_inj σ.2 h1'))
                have hslt : (σ.1 ⟨x.val, hlt⟩).val < 2 * m := (σ.1 ⟨x.val, hlt⟩).isLt
                rw [if_neg hne0, if_neg (by omega), if_neg hnev, if_neg (by omega), dif_pos hslt]
                apply Fin.ext
                exact congrArg (fun z : Fin (2 * m) => z.val) (σ.2.1 ⟨x.val, hlt⟩)
      · intro x heq
        dsimp only at heq
        have hx := x.isLt
        by_cases h0 : x.val = 0
        · rw [if_pos h0] at heq; have hval := congrArg Fin.val heq; dsimp only at hval; omega
        · by_cases h1 : x.val = 2 * m
          · rw [if_neg h0, if_pos h1] at heq; have hval := congrArg Fin.val heq; dsimp only at hval; omega
          · by_cases h2 : x.val = v0.val
            · rw [if_neg h0, if_neg h1, if_pos h2] at heq; have hval := congrArg Fin.val heq; dsimp only at hval; omega
            · by_cases h3 : x.val = 2 * m + 1
              · rw [if_neg h0, if_neg h1, if_neg h2, if_pos h3] at heq; have hval := congrArg Fin.val heq; dsimp only at hval; omega
              · have hlt : x.val < 2 * m := by omega
                rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, dif_pos hlt] at heq
                exact σ.2.2 ⟨x.val, hlt⟩ (Fin.ext (by simpa using congrArg Fin.val heq))⟩

lemma iff_not_symm {P Q : Prop} (h : P ↔ ¬ Q) : Q ↔ ¬ P :=
  ⟨fun hq hp => h.mp hp hq, fun hnp => by_contra fun hnq => hnp (h.mpr hnq)⟩

lemma triangle_prop_table (P Q R S : Prop) [Decidable P] [Decidable Q] [Decidable R] [Decidable S] :
    ((if (P ↔ ¬ Q) ∧ (R ↔ ¬ S) then (1 : ℤ) else 0) +
     (if (P ↔ ¬ S) ∧ (Q ↔ ¬ R) then (1 : ℤ) else 0) -
     (if (P ↔ ¬ R) ∧ (Q ↔ ¬ S) then (1 : ℤ) else 0)) =
    if (P ↔ ¬ Q) ∧ (R ↔ P) ∧ (S ↔ ¬ P) then 2 else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> by_cases hR : R <;> by_cases hS : S <;> simp [hP, hQ, hR, hS]

lemma triangle_step_single {m : ℕ} (hm : 1 ≤ m) (σ : Pairing (Fin (2 * m)))
    (S : Finset (Fin (2 * (m + 1)))) :
    let S' : Finset (Fin (2 * m)) := Finset.univ.filter (fun x => ⟨x.val, by omega⟩ ∈ S)
    let a : Fin (2 * (m + 1)) := ⟨2 * m, by omega⟩
    let b : Fin (2 * (m + 1)) := ⟨2 * m + 1, by omega⟩
    let z0 : Fin (2 * (m + 1)) := ⟨0, by omega⟩
    ((if IsTransversal (extendPair1 σ).1 S then (1 : ℤ) else 0) +
      (if IsTransversal (extendPair2 hm σ).1 S then (1 : ℤ) else 0) -
      (if IsTransversal (extendPair3 hm σ).1 S then (1 : ℤ) else 0)) =
      if IsTransversal σ.1 S' ∧ (a ∈ S ↔ z0 ∈ S) ∧ (b ∈ S ↔ z0 ∉ S) then 2 else 0 := by
  intro S' a b z0
  let v0 : Fin (2 * m) := σ.1 ⟨0, by omega⟩
  let v0' : Fin (2 * (m + 1)) := ⟨v0.val, by omega⟩
  have hv0_ne0 : v0.val ≠ 0 := fun h => σ.2.2 ⟨0, by omega⟩ (Fin.ext h)
  have hrest_iff : ∀ (τ : Pairing (Fin (2 * (m + 1)))),
      (∀ x : Fin (2 * m), x.val ≠ 0 → x.val ≠ v0.val → τ.1 ⟨x.val, by omega⟩ = ⟨(σ.1 x).val, by omega⟩) →
      (IsTransversal τ.1 S ↔
        (∀ x : Fin (2 * m), x.val ≠ 0 → x.val ≠ v0.val → (x ∈ S' ↔ σ.1 x ∉ S')) ∧
        (z0 ∈ S ↔ τ.1 z0 ∉ S) ∧ (v0' ∈ S ↔ τ.1 v0' ∉ S) ∧
        (a ∈ S ↔ τ.1 a ∉ S) ∧ (b ∈ S ↔ τ.1 b ∉ S)) := by
    intro τ hτ
    constructor
    · intro htr
      refine ⟨fun x hx0 hxv => ?_, htr z0, htr v0', htr a, htr b⟩
      have h1 := htr ⟨x.val, by omega⟩
      rw [hτ x hx0 hxv] at h1
      simpa [S'] using h1
    · rintro ⟨hother, hz, hv, ha, hb⟩ u
      by_cases hu0 : u.val = 0
      · have : u = z0 := Fin.ext hu0; subst this; exact hz
      · by_cases huv : u.val = v0.val
        · have : u = v0' := Fin.ext huv; subst this; exact hv
        · by_cases hua : u.val = 2 * m
          · have : u = a := Fin.ext hua; subst this; exact ha
          · by_cases hub : u.val = 2 * m + 1
            · have : u = b := Fin.ext hub; subst this; exact hb
            · have hlt : u.val < 2 * m := by have := u.isLt; omega
              have hu_eq : u = ⟨u.val, by omega⟩ := rfl
              have h1 := hother ⟨u.val, hlt⟩ hu0 huv
              simp only [S', Finset.mem_filter, Finset.mem_univ, true_and] at h1
              rw [hτ ⟨u.val, hlt⟩ hu0 huv] at *
              exact h1
  have h1_other : ∀ x : Fin (2 * m), x.val ≠ 0 → x.val ≠ v0.val →
      (extendPair1 σ).1 ⟨x.val, by omega⟩ = ⟨(σ.1 x).val, by omega⟩ := fun x _ _ => by
    simp [extendPair1, x.isLt]
  have h2_other : ∀ x : Fin (2 * m), x.val ≠ 0 → x.val ≠ v0.val →
      (extendPair2 hm σ).1 ⟨x.val, by omega⟩ = ⟨(σ.1 x).val, by omega⟩ := fun x hx0 hxv => by
    simp [extendPair2, v0, hx0, hxv, x.isLt, show x.val ≠ 2 * m by omega, show x.val ≠ 2 * m + 1 by omega]
  have h3_other : ∀ x : Fin (2 * m), x.val ≠ 0 → x.val ≠ v0.val →
      (extendPair3 hm σ).1 ⟨x.val, by omega⟩ = ⟨(σ.1 x).val, by omega⟩ := fun x hx0 hxv => by
    simp [extendPair3, v0, hx0, hxv, x.isLt, show x.val ≠ 2 * m by omega, show x.val ≠ 2 * m + 1 by omega]
  have h1_z0 : (extendPair1 σ).1 z0 = v0' := by simp [extendPair1, z0, v0', v0, show 0 < 2 * m by omega]
  have h1_v0 : (extendPair1 σ).1 v0' = z0 := by
    simp only [extendPair1, v0', v0.isLt, ↓reduceDIte]
    apply Fin.ext
    simpa [z0, v0] using congrArg Fin.val (σ.2.1 ⟨0, by omega⟩)
  have h1_a : (extendPair1 σ).1 a = b := by simp [extendPair1, a, b]
  have h1_b : (extendPair1 σ).1 b = a := by simp [extendPair1, a, b]
  have h2_z0 : (extendPair2 hm σ).1 z0 = b := by simp [extendPair2, z0, b]
  have h2_b : (extendPair2 hm σ).1 b = z0 := by simp [extendPair2, b, z0]
  have h2_v0 : (extendPair2 hm σ).1 v0' = a := by
    simp [extendPair2, v0', v0, a, hv0_ne0, show v0.val ≠ 2 * m + 1 by omega]
  have h2_a : (extendPair2 hm σ).1 a = v0' := by
    simp [extendPair2, a, v0', v0, show 2 * m ≠ 0 by omega, show 2 * m ≠ v0.val by omega]
  have h3_z0 : (extendPair3 hm σ).1 z0 = a := by simp [extendPair3, z0, a]
  have h3_a : (extendPair3 hm σ).1 a = z0 := by simp [extendPair3, a, z0, show 2 * m ≠ 0 by omega]
  have h3_v0 : (extendPair3 hm σ).1 v0' = b := by
    simp [extendPair3, v0', v0, b, hv0_ne0, show v0.val ≠ 2 * m by omega]
  have h3_b : (extendPair3 hm σ).1 b = v0' := by
    simp [extendPair3, b, v0', v0, show 2 * m + 1 ≠ v0.val by omega]
  by_cases hother : ∀ x : Fin (2 * m), x.val ≠ 0 → x.val ≠ v0.val → (x ∈ S' ↔ σ.1 x ∉ S')
  · have htr1 : IsTransversal (extendPair1 σ).1 S ↔ (z0 ∈ S ↔ v0' ∉ S) ∧ (a ∈ S ↔ b ∉ S) := by
      rw [hrest_iff _ h1_other, h1_z0, h1_v0, h1_a, h1_b]
      exact ⟨fun h => ⟨h.2.1, h.2.2.2.1⟩, fun ⟨h1, h2⟩ => ⟨hother, h1, iff_not_symm h1, h2, iff_not_symm h2⟩⟩
    have htr2 : IsTransversal (extendPair2 hm σ).1 S ↔ (z0 ∈ S ↔ b ∉ S) ∧ (v0' ∈ S ↔ a ∉ S) := by
      rw [hrest_iff _ h2_other, h2_z0, h2_v0, h2_a, h2_b]
      exact ⟨fun h => ⟨h.2.1, h.2.2.1⟩, fun ⟨h1, h2⟩ => ⟨hother, h1, h2, iff_not_symm h2, iff_not_symm h1⟩⟩
    have htr3 : IsTransversal (extendPair3 hm σ).1 S ↔ (z0 ∈ S ↔ a ∉ S) ∧ (v0' ∈ S ↔ b ∉ S) := by
      rw [hrest_iff _ h3_other, h3_z0, h3_v0, h3_a, h3_b]
      exact ⟨fun h => ⟨h.2.1, h.2.2.1⟩, fun ⟨h1, h2⟩ => ⟨hother, h1, h2, iff_not_symm h1, iff_not_symm h2⟩⟩
    have htrS' : IsTransversal σ.1 S' ↔ (z0 ∈ S ↔ v0' ∉ S) := by
      constructor
      · intro h; simpa [S', z0, v0', v0] using h ⟨0, by omega⟩
      · intro h x
        by_cases hx0 : x.val = 0
        · have hx_eq : x = ⟨0, by omega⟩ := Fin.ext hx0; rw [hx_eq]; simpa [S', z0, v0', v0] using h
        · by_cases hxv : x.val = v0.val
          · have : x = v0 := Fin.ext hxv; subst this
            have h00 : σ.1 v0 = ⟨0, by omega⟩ := σ.2.1 ⟨0, by omega⟩
            rw [h00]; simp only [S', Finset.mem_filter, Finset.mem_univ, true_and]
            exact iff_not_symm h
          · exact hother x hx0 hxv
    simp only [htr1, htr2, htr3, htrS']
    exact triangle_prop_table (z0 ∈ S) (v0' ∈ S) (a ∈ S) (b ∈ S)
  · have h1f : ¬ IsTransversal (extendPair1 σ).1 S := by rw [hrest_iff _ h1_other]; exact fun h => hother h.1
    have h2f : ¬ IsTransversal (extendPair2 hm σ).1 S := by rw [hrest_iff _ h2_other]; exact fun h => hother h.1
    have h3f : ¬ IsTransversal (extendPair3 hm σ).1 S := by rw [hrest_iff _ h3_other]; exact fun h => hother h.1
    have hS'f : ¬ IsTransversal σ.1 S' := fun h => hother (fun x _ _ => h x)
    simp [h1f, h2f, h3f, hS'f]

def permutePairing {V : Type*} (π : Equiv.Perm V) (σ : Pairing V) : Pairing V :=
  ⟨fun v => π (σ.1 (π.symm v)),
    ⟨fun v => by simp [σ.2.1], fun v h => σ.2.2 (π.symm v) (by
      have := congrArg π.symm h; simpa using this)⟩⟩

lemma permutePairing_inv {V : Type*} (π : Equiv.Perm V) (σ : Pairing V) :
    permutePairing π.symm (permutePairing π σ) = σ := by
  ext v; simp [permutePairing]

lemma isTransversal_permute {V : Type*} [DecidableEq V] (π : Equiv.Perm V) (σ : Pairing V) (S : Finset V) :
    IsTransversal (permutePairing π σ).1 S ↔ IsTransversal σ.1 (S.image π.symm) := by
  have hmem : ∀ x, x ∈ S.image π.symm ↔ π x ∈ S := fun x => by
    simp only [Finset.mem_image]
    exact ⟨fun ⟨a, ha, h⟩ => by rw [← h, Equiv.apply_symm_apply]; exact ha,
      fun h => ⟨π x, h, Equiv.symm_apply_apply π x⟩⟩
  constructor
  · intro h v
    rw [hmem v, hmem (σ.1 v)]
    simpa [permutePairing] using h (π v)
  · intro h v
    have h1 := h (π.symm v)
    rw [hmem, hmem, Equiv.apply_symm_apply] at h1
    exact h1

lemma exists_cut_isolator (q : ℕ) (hq : 1 ≤ q) (S0 : Finset (Fin (2 * q))) (hS0 : S0.card = q) :
    ∃ w : Pairing (Fin (2 * q)) → ℤ,
      ∀ S : Finset (Fin (2 * q)),
        transCount w S = if S = S0 ∨ S = Finset.univ \ S0 then (2 : ℤ) ^ (q - 1) else 0 := by
  revert hq S0 hS0
  induction q with
  | zero => intro hq; omega
  | succ m ih =>
    cases m with
    | zero =>
      intro hq S0 hS0
      refine ⟨fun _ => 1, fun S => ?_⟩
      have hcard2 : Fintype.card (Fin (2 * 1)) = 2 * 1 := by simp
      have huniq : ∀ σ : Pairing (Fin (2 * 1)), σ.1 = fun x => ⟨1 - x.val, by omega⟩ := by
        intro σ; funext x
        have hne := σ.2.2 x
        have hlt := (σ.1 x).isLt
        have hxlt := x.isLt
        apply Fin.ext
        dsimp only
        have hneval : (σ.1 x).val ≠ x.val := fun h => hne (Fin.ext h)
        omega
      have hcardS0 : S0.card = 1 := hS0
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcardS0
      subst ha
      dsimp only [transCount]
      let σ0 : Pairing (Fin (2 * 1)) := ⟨fun x => ⟨1 - x.val, by omega⟩,
        ⟨fun x => by apply Fin.ext; dsimp only; have := x.isLt; omega,
         fun x h => by have hv := congrArg Fin.val h; dsimp only at hv; have := x.isLt; omega⟩⟩
      have huniv : (Finset.univ : Finset (Pairing (Fin (2 * 1)))) = {σ0} := by
        ext σ; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Subtype.ext (huniq σ)
      rw [huniv, Finset.sum_singleton]
      have htr : IsTransversal σ0.1 S ↔ S = {a} ∨ S = Finset.univ \ {a} := by
        constructor
        · intro h
          have hSc : S.card = 1 := transversal_card_eq hcard2 σ0 S h
          obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hSc
          by_cases hab : b = a
          · exact Or.inl (by rw [hab])
          · right
            ext x
            have ha0 := a.isLt; have hb0 := b.isLt; have hx0 := x.isLt
            simp only [Finset.mem_singleton, Finset.mem_sdiff, Finset.mem_univ, true_and]
            constructor
            · rintro rfl; exact hab
            · intro hxa; apply Fin.ext
              have h1 : b.val ≠ a.val := fun h => hab (Fin.ext h)
              have h2 : x.val ≠ a.val := fun h => hxa (Fin.ext h)
              omega
        · rintro (rfl | rfl)
          · intro v
            have hv0 := v.isLt; have ha0 := a.isLt
            simp only [Finset.mem_singleton, σ0]
            constructor
            · intro h heq; have h1 := congrArg Fin.val h; have h2 := congrArg Fin.val heq; simp only at h2; omega
            · intro h; apply Fin.ext
              have h2 : 1 - v.val ≠ a.val := fun heq => h (Fin.ext heq)
              omega
          · intro v
            have hv0 := v.isLt; have ha0 := a.isLt
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton, not_not, σ0]
            constructor
            · intro h; apply Fin.ext; dsimp only
              have h1 : v.val ≠ a.val := fun heq => h (Fin.ext heq)
              omega
            · intro h heq; have h1 := congrArg Fin.val h; have h2 := congrArg Fin.val heq; simp only at h1; omega
      simp [htr]
    | succ k =>
      set m := k + 1
      intro hq S0 hS0
      have hm : 1 ≤ m := by omega
      have h2m : 2 ≤ S0.card := by omega
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < S0.card)
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hz]; omega : 0 < (S0.erase z).card)
      have haz : a ≠ z := (Finset.mem_erase.mp ha).1
      have haS0 : a ∈ S0 := Finset.mem_of_mem_erase ha
      have hcompl_pos : 0 < (Finset.univ \ S0).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S0), Finset.card_univ, Fintype.card_fin, hS0]; omega
      obtain ⟨b, hb⟩ := Finset.card_pos.mp hcompl_pos
      have hbS0 : b ∉ S0 := (Finset.mem_sdiff.mp hb).2
      have hbz : b ≠ z := fun h => hbS0 (h ▸ hz)
      have hba : b ≠ a := fun h => hbS0 (h ▸ haS0)
      let p0 : Fin (2 * (m + 1)) := ⟨0, by omega⟩
      let pa : Fin (2 * (m + 1)) := ⟨2 * m, by omega⟩
      let pb : Fin (2 * (m + 1)) := ⟨2 * m + 1, by omega⟩
      have hp0_ne_pa : p0 ≠ pa := fun h => by have := congrArg Fin.val h; dsimp only [p0, pa] at this; omega
      have hp0_ne_pb : p0 ≠ pb := fun h => by have := congrArg Fin.val h; dsimp only [p0, pb] at this; omega
      have hpa_ne_pb : pa ≠ pb := fun h => by have := congrArg Fin.val h; dsimp only [pa, pb] at this; omega
      let rest1 : Finset (Fin (2 * (m + 1))) := Finset.univ \ {p0, pa, pb}
      let rest2 : Finset (Fin (2 * (m + 1))) := Finset.univ \ {z, a, b}
      have hcard_r1 : rest1.card = 2 * (m + 1) - 3 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        have h1 : ({p0, pa, pb} : Finset (Fin (2 * (m + 1)))).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hpa_ne_pb]
          simp [hp0_ne_pa, hp0_ne_pb]
        rw [h1]
      have hcard_r2 : rest2.card = 2 * (m + 1) - 3 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        have h1 : ({z, a, b} : Finset (Fin (2 * (m + 1)))).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hba.symm]
          simp [haz.symm, hbz.symm]
        rw [h1]
      let er : ↥rest1 ≃ ↥rest2 := Fintype.equivOfCardEq (by simp [hcard_r1, hcard_r2])
      let π : Equiv.Perm (Fin (2 * (m + 1))) :=
        { toFun := fun x =>
            if h1 : x = p0 then z
            else if h2 : x = pa then a
            else if h3 : x = pb then b
            else (er ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [h1, h2, h3]⟩⟩).val
          invFun := fun y =>
            if h1 : y = z then p0
            else if h2 : y = a then pa
            else if h3 : y = b then pb
            else (er.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [h1, h2, h3]⟩⟩).val
          left_inv := fun x => by
            by_cases h1 : x = p0
            · subst h1; simp
            · by_cases h2 : x = pa
              · subst h2; simp [h1, haz]
              · by_cases h3 : x = pb
                · subst h3; simp [h1, h2, hbz, hba]
                · simp only [h1, h2, h3, ↓reduceDIte]
                  have hmem := (er ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [h1, h2, h3]⟩⟩).2
                  simp only [rest2, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
                    Finset.mem_singleton, not_or] at hmem
                  simp only [hmem.1, hmem.2.1, hmem.2.2, ↓reduceDIte]
                  exact congrArg Subtype.val (er.symm_apply_apply ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [h1, h2, h3]⟩⟩)
          right_inv := fun y => by
            by_cases h1 : y = z
            · subst h1; simp
            · by_cases h2 : y = a
              · subst h2; simp [h1, hp0_ne_pa.symm]
              · by_cases h3 : y = b
                · subst h3; simp [h1, h2, hp0_ne_pb.symm, hpa_ne_pb.symm]
                · simp only [h1, h2, h3, ↓reduceDIte]
                  have hmem := (er.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [h1, h2, h3]⟩⟩).2
                  simp only [rest1, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
                    Finset.mem_singleton, not_or] at hmem
                  simp only [hmem.1, hmem.2.1, hmem.2.2, ↓reduceDIte]
                  exact congrArg Subtype.val (er.apply_symm_apply ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [h1, h2, h3]⟩⟩) }
      let T0 : Finset (Fin (2 * (m + 1))) := S0.image π.symm
      have hp0_T0 : p0 ∈ T0 := Finset.mem_image.mpr ⟨z, hz, by simp [π]⟩
      have hpa_T0 : pa ∈ T0 := Finset.mem_image.mpr ⟨a, haS0, by simp [π, haz]⟩
      have hpb_T0 : pb ∉ T0 := by
        intro h; rcases Finset.mem_image.mp h with ⟨u, hu, heq⟩
        have : u = π pb := by rw [← heq, Equiv.apply_symm_apply]
        have hπpb : π pb = b := by simp [π, hp0_ne_pb.symm, hpa_ne_pb.symm]
        rw [hπpb] at this; exact hbS0 (this ▸ hu)
      let T0' : Finset (Fin (2 * m)) := Finset.univ.filter (fun x => ⟨x.val, by omega⟩ ∈ T0)
      have hT0'_card : T0'.card = m := by
        have hT0_card : T0.card = m + 1 := by
          dsimp only [T0]; rw [Finset.card_image_of_injective _ π.symm.injective, hS0]
        have hEq : T0 = T0'.image (fun x : Fin (2 * m) => (⟨x.val, by omega⟩ : Fin (2 * (m + 1)))) ∪ {pa} := by
          ext u
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton, T0', Finset.mem_filter,
            Finset.mem_univ, true_and]
          constructor
          · intro hu
            by_cases hlt : u.val < 2 * m
            · exact Or.inl ⟨⟨u.val, hlt⟩, hu, rfl⟩
            · right
              have hne : u ≠ pb := fun h => hpb_T0 (h ▸ hu)
              apply Fin.ext; have hu_lt := u.isLt
              have hneval : u.val ≠ 2 * m + 1 := fun h => hne (Fin.ext h)
              dsimp only [pa]; omega
          · rintro (⟨x, hx, rfl⟩ | rfl)
            · exact hx
            · exact hpa_T0
        have hdisj : Disjoint (T0'.image (fun x : Fin (2 * m) => (⟨x.val, by omega⟩ : Fin (2 * (m + 1))))) {pa} := by
          rw [Finset.disjoint_right]; intro u hu hmem
          rw [Finset.mem_singleton.mp hu] at hmem
          rcases Finset.mem_image.mp hmem with ⟨x, _, heq⟩
          have hval := congrArg Fin.val heq; have hx_lt := x.isLt; dsimp only [pa] at hval; omega
        have hinj : Function.Injective (fun x : Fin (2 * m) => (⟨x.val, by omega⟩ : Fin (2 * (m + 1)))) :=
          fun x1 x2 h => Fin.ext (congrArg (fun z : Fin (2 * (m + 1)) => z.val) h)
        rw [hEq, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj,
          Finset.card_singleton] at hT0_card
        omega
      obtain ⟨w', hw'⟩ := ih hm T0' hT0'_card
      let wT : Pairing (Fin (2 * (m + 1))) → ℤ := fun τ =>
        ∑ σ : Pairing (Fin (2 * m)), w' σ *
          ((if extendPair1 σ = τ then (1 : ℤ) else 0) +
           (if extendPair2 hm σ = τ then (1 : ℤ) else 0) -
           (if extendPair3 hm σ = τ then (1 : ℤ) else 0))
      have hwT : ∀ T : Finset (Fin (2 * (m + 1))),
          transCount wT T = if T = T0 ∨ T = Finset.univ \ T0 then (2 : ℤ) ^ m else 0 := by
        intro T
        let T' : Finset (Fin (2 * m)) := Finset.univ.filter (fun x => ⟨x.val, by omega⟩ ∈ T)
        have hswap : transCount wT T = ∑ σ : Pairing (Fin (2 * m)), w' σ *
            ((if IsTransversal (extendPair1 σ).1 T then (1 : ℤ) else 0) +
             (if IsTransversal (extendPair2 hm σ).1 T then (1 : ℤ) else 0) -
             (if IsTransversal (extendPair3 hm σ).1 T then (1 : ℤ) else 0)) := by
          dsimp only [transCount, wT]
          have h1 : ∀ τ : Pairing (Fin (2 * (m + 1))),
              (if IsTransversal τ.1 T then ∑ σ : Pairing (Fin (2 * m)), w' σ *
                ((if extendPair1 σ = τ then (1 : ℤ) else 0) +
                 (if extendPair2 hm σ = τ then (1 : ℤ) else 0) -
                 (if extendPair3 hm σ = τ then (1 : ℤ) else 0)) else 0) =
              ∑ σ : Pairing (Fin (2 * m)), w' σ *
                (if IsTransversal τ.1 T then
                  ((if extendPair1 σ = τ then (1 : ℤ) else 0) +
                   (if extendPair2 hm σ = τ then (1 : ℤ) else 0) -
                   (if extendPair3 hm σ = τ then (1 : ℤ) else 0)) else 0) := by
            intro τ; split_ifs <;> simp
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun σ _ => ?_)
          rw [← Finset.mul_sum]
          congr 1
          have hsp : ∀ τ : Pairing (Fin (2 * (m + 1))),
              (if IsTransversal τ.1 T then
                ((if extendPair1 σ = τ then (1 : ℤ) else 0) +
                 (if extendPair2 hm σ = τ then (1 : ℤ) else 0) -
                 (if extendPair3 hm σ = τ then (1 : ℤ) else 0)) else 0) =
              (if extendPair1 σ = τ then (if IsTransversal τ.1 T then (1 : ℤ) else 0) else 0) +
              (if extendPair2 hm σ = τ then (if IsTransversal τ.1 T then (1 : ℤ) else 0) else 0) -
              (if extendPair3 hm σ = τ then (if IsTransversal τ.1 T then (1 : ℤ) else 0) else 0) := by
            intro τ; split_ifs <;> ring
          simp_rw [hsp]
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
          simp
        rw [hswap]
        simp_rw [triangle_step_single hm _ T]
        by_cases hcond : (pa ∈ T ↔ p0 ∈ T) ∧ (pb ∈ T ↔ p0 ∉ T)
        · have heach : ∀ σ : Pairing (Fin (2 * m)),
              w' σ * (if IsTransversal σ.1 T' ∧ (pa ∈ T ↔ p0 ∈ T) ∧ (pb ∈ T ↔ p0 ∉ T) then (2 : ℤ) else 0) =
              2 * (if IsTransversal σ.1 T' then w' σ else 0) := by
            intro σ; simp only [hcond, and_true]; split_ifs <;> ring
          rw [Finset.sum_congr rfl (fun σ _ => heach σ)]
          rw [← Finset.mul_sum]
          change 2 * transCount w' T' = _
          rw [hw' T']
          have hiff : (T' = T0' ∨ T' = Finset.univ \ T0') ↔ (T = T0 ∨ T = Finset.univ \ T0) := by
            constructor
            · rintro (heq | heq)
              · left
                ext u
                by_cases hlt : u.val < 2 * m
                · have : (⟨u.val, hlt⟩ : Fin (2 * m)) ∈ T' ↔ (⟨u.val, hlt⟩ : Fin (2 * m)) ∈ T0' := by rw [heq]
                  simpa [T', T0'] using this
                · have hp0 : p0 ∈ T ↔ p0 ∈ T0 := by
                    have : (⟨0, by omega⟩ : Fin (2 * m)) ∈ T' ↔ (⟨0, by omega⟩ : Fin (2 * m)) ∈ T0' := by rw [heq]
                    simpa [T', T0', p0] using this
                  by_cases hua : u = pa
                  · subst hua; exact hcond.1.trans (hp0.trans (iff_of_true hp0_T0 hpa_T0))
                  · have hub : u = pb := by
                      apply Fin.ext; dsimp only [pb]; have := u.isLt
                      have : u.val ≠ 2 * m := fun h => hua (Fin.ext h); omega
                    subst hub
                    exact hcond.2.trans ((not_congr hp0).trans (iff_of_false (not_not.mpr hp0_T0) hpb_T0))
              · right
                ext u
                simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
                by_cases hlt : u.val < 2 * m
                · have : (⟨u.val, hlt⟩ : Fin (2 * m)) ∈ T' ↔ (⟨u.val, hlt⟩ : Fin (2 * m)) ∈ Finset.univ \ T0' := by rw [heq]
                  simpa [T', T0'] using this
                · have hp0 : p0 ∈ T ↔ p0 ∉ T0 := by
                    have : (⟨0, by omega⟩ : Fin (2 * m)) ∈ T' ↔ (⟨0, by omega⟩ : Fin (2 * m)) ∈ Finset.univ \ T0' := by rw [heq]
                    simpa [T', T0', p0] using this
                  by_cases hua : u = pa
                  · subst hua; exact hcond.1.trans (hp0.trans (iff_of_false (not_not.mpr hp0_T0) (not_not.mpr hpa_T0)))
                  · have hub : u = pb := by
                      apply Fin.ext; dsimp only [pb]; have := u.isLt
                      have : u.val ≠ 2 * m := fun h => hua (Fin.ext h); omega
                    subst hub
                    exact hcond.2.trans ((not_congr hp0).trans (by simp [hp0_T0, hpb_T0]))
            · rintro (rfl | rfl)
              · left; rfl
              · right; ext x; simp [T', T0']
          by_cases hT : T = T0 ∨ T = Finset.univ \ T0
          · have hT' := hiff.mpr hT
            simp only [hT, hT', ↓reduceIte]
            rw [← pow_succ', Nat.sub_add_cancel hm]
          · have hT' : ¬ (T' = T0' ∨ T' = Finset.univ \ T0') := fun h => hT (hiff.mp h)
            simp [hT, hT']
        · have hnotT : ¬ (T = T0 ∨ T = Finset.univ \ T0) := by
            rintro (rfl | rfl)
            · exact hcond ⟨by simp [hpa_T0, hp0_T0], by simp [hpb_T0, hp0_T0]⟩
            · exact hcond ⟨by simp [hpa_T0, hp0_T0], by simp [hpb_T0, hp0_T0]⟩
          simp only [hnotT, ↓reduceIte]
          exact Finset.sum_eq_zero fun σ _ => by rw [if_neg (fun h => hcond h.2), mul_zero]
      refine ⟨fun σ => wT (permutePairing π.symm σ), fun S => ?_⟩
      have htr_eq : transCount (fun σ => wT (permutePairing π.symm σ)) S = transCount wT (S.image π.symm) := by
        dsimp only [transCount]
        refine Finset.sum_bij (fun σ _ => permutePairing π.symm σ) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro σ1 _ σ2 _ heq
          have hinv : ∀ σ, permutePairing π (permutePairing π.symm σ) = σ := fun σ => by ext v; simp [permutePairing]
          have := congrArg (permutePairing π) heq
          simpa [hinv] using this
        · intro τ _
          exact ⟨permutePairing π τ, Finset.mem_univ _, permutePairing_inv π τ⟩
        · intro σ _
          have hiff : IsTransversal σ.1 S ↔ IsTransversal (permutePairing π.symm σ).1 (S.image π.symm) := by
            have h1 := isTransversal_permute π.symm σ (S.image π.symm)
            have himg : (S.image π.symm).image π.symm.symm = S := by ext v; simp [Finset.mem_image]
            rw [himg] at h1
            exact h1.symm
          simp [hiff]
      rw [htr_eq, hwT (S.image π.symm)]
      have hiffS : (S.image π.symm = T0 ∨ S.image π.symm = Finset.univ \ T0) ↔
          (S = S0 ∨ S = Finset.univ \ S0) := by
        have hT0_img : T0 = S0.image π.symm := rfl
        have hT0c : Finset.univ \ T0 = (Finset.univ \ S0).image π.symm := by
          ext u; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, T0, Finset.mem_image]
          constructor
          · intro h; refine ⟨π u, fun hS => h ⟨π u, hS, by simp⟩, by simp⟩
          · rintro ⟨v, hv, rfl⟩ ⟨w, hw, heq⟩; exact hv (π.symm.injective heq ▸ hw)
        rw [hT0c]
        have hinj : ∀ A B : Finset (Fin (2 * (m + 1))), A.image π.symm = B.image π.symm ↔ A = B := by
          intro A B; constructor
          · intro heq; ext v
            have : π.symm v ∈ A.image π.symm ↔ π.symm v ∈ B.image π.symm := by rw [heq]
            simpa [Finset.mem_image, π.symm.injective.eq_iff] using this
          · intro h; rw [h]
        rw [hinj S S0, hinj S (Finset.univ \ S0)]
      simp only [hiffS, show m + 1 - 1 = m by omega]

lemma exists_uniform_two_pow (q : ℕ) (hq : 1 ≤ q) :
    ∃ w : Pairing (Fin (2 * q)) → ℤ,
      ∀ S : Finset (Fin (2 * q)), S.card = q → transCount w S = (2 : ℤ) ^ (q - 1) := by
  let halfCuts : Finset (Finset (Fin (2 * q))) :=
    Finset.univ.filter (fun S : Finset (Fin (2 * q)) => S.card = q ∧ (⟨0, by omega⟩ : Fin (2 * q)) ∈ S)
  choose wCut hwCut using fun S0 (h : S0 ∈ halfCuts) =>
    exists_cut_isolator q hq S0 (Finset.mem_filter.mp h).2.1
  refine ⟨fun σ => ∑ S0 ∈ halfCuts.attach, wCut S0.1 S0.2 σ, fun S hS => ?_⟩
  have hlin : transCount (fun σ => ∑ S0 ∈ halfCuts.attach, wCut S0.1 S0.2 σ) S =
      ∑ S0 ∈ halfCuts.attach, transCount (wCut S0.1 S0.2) S := by
    dsimp only [transCount]
    have h1 : ∀ σ : Pairing (Fin (2 * q)),
        (if IsTransversal σ.1 S then ∑ S0 ∈ halfCuts.attach, wCut S0.1 S0.2 σ else 0) =
        ∑ S0 ∈ halfCuts.attach, if IsTransversal σ.1 S then wCut S0.1 S0.2 σ else 0 := by
      intro σ; split_ifs <;> simp
    simp_rw [h1]
    exact Finset.sum_comm
  rw [hlin]
  have heach : ∀ x ∈ halfCuts.attach,
      transCount (wCut x.1 x.2) S = if S = x.1 ∨ S = Finset.univ \ x.1 then (2 : ℤ) ^ (q - 1) else 0 :=
    fun x _ => hwCut x.1 x.2 S
  rw [Finset.sum_congr rfl heach]
  let z0 : Fin (2 * q) := ⟨0, by omega⟩
  let Srep : Finset (Fin (2 * q)) := if z0 ∈ S then S else Finset.univ \ S
  have hSrep_mem : Srep ∈ halfCuts := by
    dsimp only [Srep, halfCuts]
    by_cases hz : z0 ∈ S
    · simp [hz, hS, z0]
    · simp only [hz, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
      refine ⟨?_, hz⟩
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin, hS]; omega
  have huniq : ∀ x : {S0 // S0 ∈ halfCuts}, (S = x.1 ∨ S = Finset.univ \ x.1) ↔ x = ⟨Srep, hSrep_mem⟩ := by
    intro x
    have hx0 : z0 ∈ x.1 := (Finset.mem_filter.mp x.2).2.2
    constructor
    · rintro (rfl | rfl)
      · apply Subtype.ext; dsimp only [Srep]; simp [hx0]
      · apply Subtype.ext; dsimp only [Srep]
        have hnz : z0 ∉ Finset.univ \ x.1 := by simp [hx0]
        simp only [hnz, ↓reduceIte]
        ext v; simp
    · rintro rfl
      dsimp only [Srep]
      by_cases hz : z0 ∈ S
      · left; simp [hz]
      · right; simp only [hz, ↓reduceIte]; ext v; simp
  simp_rw [huniq]
  simp

end TriangleIsolation

theorem main (q : Nat) (hq : 2 ≤ q) :
  let V := Fin (2*q)
  let j := q/2
  let c := (2*j).choose j
  let B := c / 2^(c.factorization 2)
  let attains := fun (b : Nat) =>
    ∃ (r : Nat) (F : Fin r → Finset (Finset V)),
      (∀ i, (∀ X ∈ F i, X.card % 2 = 0) ∧
        ∀ X ∈ F i, ∀ Y ∈ F i, X ∩ Y ∈ F i ∧ X ∪ Y ∈ F i) ∧
      (∀ X : Finset V, X.card % 2 = 0 →
        b ≤ (Finset.univ.filter (fun i => X ∈ F i)).card) ∧
      r * q.choose j = b * (2*q).choose (2*j)
  4^j ≤ (2*j+1)*(j+1)*B ∧
    (∀ b : Nat, 0 < b → attains b → B ∣ b) ∧
    ∃ N : Nat, ∀ b : Nat, N ≤ b → 0 < b → B ∣ b → attains b := by
  intro V j c B attains
  have hcardV : Fintype.card V = 2 * q := Fintype.card_fin (2 * q)
  have hc_pos : 0 < c := Nat.choose_pos (by omega)
  have hdvdc : 2 ^ (c.factorization 2) ∣ c := Nat.ordProj_dvd c 2
  have hc_eq : 2 ^ (c.factorization 2) * B = c := Nat.mul_div_cancel' hdvdc
  have hB_odd : ¬ 2 ∣ B := by
    have h1 := Nat.ordCompl_pos 2 (Nat.ne_of_gt hc_pos)
    exact Nat.not_dvd_ordCompl Nat.prime_two (Nat.ne_of_gt hc_pos)
  have hB_pos : 0 < B := Nat.ordCompl_pos 2 (Nat.ne_of_gt hc_pos)
  refine ⟨part1_bound j, ?_, ?_⟩
  · intro b hb hatt
    rcases hatt with ⟨r, F, hFlatt, hFcov, hratio⟩
    have hcard_mid : ∀ i : Fin r, ((F i).filter (fun X => X.card = 2 * j)).card ≤ q.choose j :=
      fun i => (full_pairing_of_lattice hcardV (F i) (hFlatt i).1 (hFlatt i).2 j).1
    let layer2j : Finset (Finset V) := Finset.univ.filter (fun X : Finset V => X.card = 2 * j)
    have hlayer_card : layer2j.card = (2 * q).choose (2 * j) := by
      have : layer2j = Finset.powersetCard (2 * j) (Finset.univ : Finset V) := by
        ext X; simp [layer2j, Finset.mem_powersetCard]
      rw [this, Finset.card_powersetCard, Finset.card_univ, hcardV]
    have hdbl : ∑ X ∈ layer2j, (Finset.univ.filter (fun i : Fin r => X ∈ F i)).card =
        ∑ i : Fin r, ((F i).filter (fun X => X.card = 2 * j)).card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have : ∑ X ∈ layer2j, (if X ∈ F i then 1 else 0) = ∑ X ∈ F i, if X.card = 2 * j then 1 else 0 := by
        rw [← Finset.card_filter, ← Finset.card_filter]
        congr 1; ext X; simp [layer2j, and_comm]
      exact this
    have hlow_sum : b * (2 * q).choose (2 * j) ≤
        ∑ X ∈ layer2j, (Finset.univ.filter (fun i : Fin r => X ∈ F i)).card := by
      calc b * (2 * q).choose (2 * j)
          = ∑ _X ∈ layer2j, b := by rw [Finset.sum_const, hlayer_card, smul_eq_mul, mul_comm]
        _ ≤ ∑ X ∈ layer2j, (Finset.univ.filter (fun i : Fin r => X ∈ F i)).card :=
            Finset.sum_le_sum (fun X hX => hFcov X (by have := (Finset.mem_filter.mp hX).2; omega))
    have hhigh_sum : ∑ i : Fin r, ((F i).filter (fun X => X.card = 2 * j)).card ≤ r * q.choose j := by
      calc ∑ i : Fin r, ((F i).filter (fun X => X.card = 2 * j)).card
          ≤ ∑ _i : Fin r, q.choose j := Finset.sum_le_sum (fun i _ => hcard_mid i)
        _ = r * q.choose j := by simp
    have hall_eq_i : ∀ i : Fin r, ((F i).filter (fun X => X.card = 2 * j)).card = q.choose j := by
      have hsum_eq : ∑ i : Fin r, ((F i).filter (fun X => X.card = 2 * j)).card = ∑ _i : Fin r, q.choose j := by
        have : ∑ _i : Fin r, q.choose j = r * q.choose j := by simp
        omega
      intro i
      by_contra hne
      have hlt : ((F i).filter (fun X => X.card = 2 * j)).card < q.choose j :=
        Nat.lt_of_le_of_ne (hcard_mid i) hne
      have hstrict : ∑ i' : Fin r, ((F i').filter (fun X => X.card = 2 * j)).card < ∑ _i' : Fin r, q.choose j :=
        Finset.sum_lt_sum (fun i' _ => hcard_mid i') ⟨i, Finset.mem_univ i, hlt⟩
      omega
    have hall_eq_X : ∀ X ∈ layer2j, (Finset.univ.filter (fun i : Fin r => X ∈ F i)).card = b := by
      have hsum_eq : ∑ X ∈ layer2j, (Finset.univ.filter (fun i : Fin r => X ∈ F i)).card = ∑ _X ∈ layer2j, b := by
        have : ∑ _X ∈ layer2j, b = b * (2 * q).choose (2 * j) := by
          rw [Finset.sum_const, hlayer_card, smul_eq_mul, mul_comm]
        omega
      intro X hX
      by_contra hne
      have hge : b ≤ (Finset.univ.filter (fun i : Fin r => X ∈ F i)).card :=
        hFcov X (by have := (Finset.mem_filter.mp hX).2; omega)
      have hlt : b < (Finset.univ.filter (fun i : Fin r => X ∈ F i)).card :=
        Nat.lt_of_le_of_ne hge (Ne.symm hne)
      have hstrict : ∑ _X' ∈ layer2j, b < ∑ X' ∈ layer2j, (Finset.univ.filter (fun i : Fin r => X' ∈ F i)).card :=
        Finset.sum_lt_sum (fun X' hX' => hFcov X' (by have := (Finset.mem_filter.mp hX').2; omega)) ⟨X, hX, hlt⟩
      omega
    choose σF hσF using fun i : Fin r =>
      (full_pairing_of_lattice hcardV (F i) (hFlatt i).1 (hFlatt i).2 j).2 (hall_eq_i i)
    let w : Pairing V → ℤ := fun σ => ((Finset.univ.filter (fun i : Fin r => σF i = σ)).card : ℤ)
    have hw_sum : ∑ σ : Pairing V, w σ = (r : ℤ) := by
      dsimp only [w]
      have hnat : ∑ σ : Pairing V, (Finset.univ.filter (fun i : Fin r => σF i = σ)).card = r := by
        simp_rw [Finset.card_filter]
        rw [Finset.sum_comm]
        simp
      exact_mod_cast hnat
    have hw_mid : ∀ X : Finset V, X.card = 2 * j → layerCount w X = (b : ℤ) := by
      intro X hXc
      have hnat : ∑ σ : Pairing V, (if Respects σ.1 X then (Finset.univ.filter (fun i : Fin r => σF i = σ)).card else 0) =
          (Finset.univ.filter (fun i : Fin r => X ∈ F i)).card := by
        have h1 : ∀ σ : Pairing V,
            (if Respects σ.1 X then (Finset.univ.filter (fun i : Fin r => σF i = σ)).card else 0) =
            ∑ i : Fin r, if σF i = σ ∧ Respects σ.1 X then 1 else 0 := by
          intro σ; rw [Finset.card_filter]; split_ifs <;> simp [*]
        simp_rw [h1]
        rw [Finset.sum_comm]
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have h2 : ∑ σ : Pairing V, (if σF i = σ ∧ Respects σ.1 X then 1 else 0) =
            if Respects (σF i).1 X then 1 else 0 := by
          by_cases hR : Respects (σF i).1 X
          · have : ∀ σ : Pairing V, (if σF i = σ ∧ Respects σ.1 X then 1 else 0) = if σF i = σ then 1 else 0 := by
              intro σ; by_cases h : σF i = σ
              · subst h; simp [hR]
              · simp [h]
            simp_rw [this]; simp [hR]
          · have : ∀ σ : Pairing V, (if σF i = σ ∧ Respects σ.1 X then 1 else 0) = 0 := by
              intro σ; by_cases h : σF i = σ
              · subst h; simp [hR]
              · simp [h]
            simp_rw [this]; simp [hR]
        rw [h2]; simp only [hσF i X hXc]
      have hXmem : X ∈ layer2j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hXc⟩
      rw [hall_eq_X X hXmem] at hnat
      dsimp only [layerCount, w]
      have hcast : ∑ σ : Pairing V, (if Respects σ.1 X then ((Finset.univ.filter (fun i : Fin r => σF i = σ)).card : ℤ) else 0) =
          ((∑ σ : Pairing V, if Respects σ.1 X then (Finset.univ.filter (fun i : Fin r => σF i = σ)).card else 0 : ℕ) : ℤ) := by
        push_cast; refine Finset.sum_congr rfl (fun σ _ => by split_ifs <;> simp)
      rw [hcast, hnat]
    have hunif_layer := layer_uniform_of_middle hcardV w (b : ℤ) hw_mid
    obtain ⟨T, hT⟩ := trans_uniform_of_layer_uniform hcardV w hunif_layer
    have hdblT := double_count_trans hcardV w
    have hT_nonneg : 0 ≤ T := by
      have hS0 : ∃ S0 : Finset V, S0.card = q := by
        refine ⟨Finset.univ.filter (fun x : V => x.val < q), ?_⟩
        have hEq : Finset.univ.filter (fun x : V => x.val < q) =
            (Finset.univ : Finset (Fin q)).image (fun i : Fin q => (⟨i.val, by omega⟩ : V)) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨fun h => ⟨⟨x.val, h⟩, rfl⟩, fun ⟨i, hi⟩ => hi ▸ i.isLt⟩
        rw [hEq, Finset.card_image_of_injective _ (fun (a b : Fin q) h => Fin.ext (congrArg (fun z : V => z.val) h)),
          Finset.card_univ, Fintype.card_fin]
      rcases hS0 with ⟨S0, hS0⟩
      rw [← hT S0 hS0]
      dsimp only [transCount, w]
      exact Finset.sum_nonneg (fun σ _ => by split_ifs <;> positivity)
    lift T to ℕ using hT_nonneg
    have hcut_card : (Finset.univ.filter (fun S : Finset V => S.card = q)).card = (2 * q).choose q := by
      have : Finset.univ.filter (fun S : Finset V => S.card = q) = Finset.powersetCard q (Finset.univ : Finset V) := by
        ext S; simp [Finset.mem_powersetCard]
      rw [this, Finset.card_powersetCard, Finset.card_univ, hcardV]
    have hT_eq : (2 * q).choose q * T = 2 ^ q * r := by
      have h1 : ∑ S ∈ Finset.univ.filter (fun S : Finset V => S.card = q), transCount w S =
          ((2 * q).choose q : ℤ) * (T : ℤ) := by
        rw [Finset.sum_congr rfl (fun S hS => hT S (Finset.mem_filter.mp hS).2),
          Finset.sum_const, hcut_card, nsmul_eq_mul]
      rw [h1, hw_sum] at hdblT
      exact_mod_cast hdblT
    have hid := middle_transversal_identity q
    have hrel : c * T = 2 ^ (2 * j) * b := by
      have hpos : 0 < 2 ^ q * (2 * q).choose (2 * j) := by
        have : 0 < (2 * q).choose (2 * j) := Nat.choose_pos (by omega)
        positivity
      have hmul : (c * T) * (2 ^ q * (2 * q).choose (2 * j)) =
          (2 ^ (2 * j) * b) * (2 ^ q * (2 * q).choose (2 * j)) := by
        calc (c * T) * (2 ^ q * (2 * q).choose (2 * j))
            = (2 ^ q * (2 * q).choose (2 * j) * c) * T := by ring
          _ = ((2 * q).choose q * q.choose j * 2 ^ (2 * j)) * T := by rw [← hid]
          _ = ((2 * q).choose q * T) * q.choose j * 2 ^ (2 * j) := by ring
          _ = (2 ^ q * r) * q.choose j * 2 ^ (2 * j) := by rw [hT_eq]
          _ = 2 ^ q * (r * q.choose j) * 2 ^ (2 * j) := by ring
          _ = 2 ^ q * (b * (2 * q).choose (2 * j)) * 2 ^ (2 * j) := by rw [hratio]
          _ = (2 ^ (2 * j) * b) * (2 ^ q * (2 * q).choose (2 * j)) := by ring
      exact Nat.eq_of_mul_eq_mul_right hpos hmul
    have hB_dvd_c : B ∣ c := ⟨2 ^ (c.factorization 2), by linarith [hc_eq]⟩
    have hB_dvd_prod : B ∣ 2 ^ (2 * j) * b := by
      rw [← hrel]; exact dvd_mul_of_dvd_left hB_dvd_c T
    have hcop : Nat.Coprime B (2 ^ (2 * j)) := by
      apply Nat.Coprime.pow_right
      exact (Nat.prime_two.coprime_iff_not_dvd.mpr hB_odd).symm
    exact hcop.dvd_of_dvd_mul_left hB_dvd_prod
  · set vq := (q.factorial).factorization 2
    set t0 := 2 ^ vq
    set A := q.factorial / t0
    have hdvd_q : t0 ∣ q.factorial := Nat.ordProj_dvd q.factorial 2
    have hq_eq : t0 * A = q.factorial := Nat.mul_div_cancel' hdvd_q
    have hA_pos : 0 < A := Nat.ordCompl_pos 2 (Nat.factorial_ne_zero q)
    have hA_odd : ¬ 2 ∣ A := Nat.not_dvd_ordCompl Nat.prime_two (Nat.factorial_ne_zero q)
    have hvq_le : vq ≤ q - 1 := fact_q_two_le q (by omega)
    set D := 2 ^ (q - 1 - vq)
    have hD_eq : t0 * D = 2 ^ (q - 1) := by
      dsimp only [t0, D]; rw [← pow_add, Nat.add_sub_of_le hvq_le]
    have hcop_AD : Nat.Coprime A D := by
      apply Nat.Coprime.pow_right
      exact (Nat.prime_two.coprime_iff_not_dvd.mpr hA_odd).symm
    have hbez : (1 : ℤ) = (A : ℤ) * Nat.gcdA A D + (D : ℤ) * Nat.gcdB A D := by
      have h := Nat.gcd_eq_gcd_ab A D
      rw [hcop_AD.gcd_eq_one] at h
      simpa using h
    let x : ℤ := Nat.gcdA A D
    let y : ℤ := Nat.gcdB A D
    obtain ⟨wTri, hwTri⟩ := exists_uniform_two_pow q (by omega)
    let wFull : Pairing V → ℤ := fun _ => 1
    have hwFull : ∀ S : Finset V, S.card = q → transCount wFull S = (q.factorial : ℤ) := by
      intro S hS
      dsimp only [transCount, wFull]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast card_transversal_pairings hcardV S hS
    let wUnit : Pairing V → ℤ := fun σ => x * wFull σ + y * wTri σ
    have hwUnit : ∀ S : Finset V, S.card = q → transCount wUnit S = (t0 : ℤ) := by
      intro S hS
      have hlin : transCount wUnit S = x * transCount wFull S + y * transCount wTri S := by
        dsimp only [transCount, wUnit]
        have h1 : ∀ σ : Pairing V, (if IsTransversal σ.1 S then x * wFull σ + y * wTri σ else 0) =
            x * (if IsTransversal σ.1 S then wFull σ else 0) +
            y * (if IsTransversal σ.1 S then wTri σ else 0) := by
          intro σ; split_ifs <;> ring
        simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
      rw [hlin, hwFull S hS, hwTri S hS]
      have h1 : (q.factorial : ℤ) = (t0 : ℤ) * (A : ℤ) := by exact_mod_cast hq_eq.symm
      have h2 : (2 : ℤ) ^ (q - 1) = (t0 : ℤ) * (D : ℤ) := by exact_mod_cast hD_eq.symm
      rw [h1, h2]
      calc x * ((t0 : ℤ) * (A : ℤ)) + y * ((t0 : ℤ) * (D : ℤ))
          = (t0 : ℤ) * ((A : ℤ) * x + (D : ℤ) * y) := by ring
        _ = (t0 : ℤ) * 1 := by rw [← hbez]
        _ = (t0 : ℤ) := mul_one _
    let C0 : ℕ := A * (Finset.univ.sup (fun σ : Pairing V => (wUnit σ).natAbs))
    refine ⟨C0 * A * B, fun b hbN hbpos hBdiv => ?_⟩
    rcases hBdiv with ⟨k, rfl⟩
    have hk_ge : C0 * A ≤ k := by
      have : C0 * A * B ≤ B * k := by linarith [hbN]
      have : C0 * A * B ≤ k * B := by linarith
      exact Nat.le_of_mul_le_mul_right this hB_pos
    set d := (k - C0 * A) / A
    set m := (k - C0 * A) % A
    have hm_lt : m < A := Nat.mod_lt _ hA_pos
    have hk_eq : k = (C0 + d) * A + m := by
      have hdiv := Nat.div_add_mod (k - C0 * A) A
      have hdm : A * d + m = k - C0 * A := hdiv
      have hexp : (C0 + d) * A + m = C0 * A + (A * d + m) := by ring
      omega
    let w : Pairing V → ℤ := fun σ => (m : ℤ) * wUnit σ + ((C0 + d : ℕ) : ℤ) * wFull σ
    have hw_nonneg : ∀ σ : Pairing V, 0 ≤ w σ := by
      intro σ
      have habs : (wUnit σ).natAbs ≤ Finset.univ.sup (fun τ : Pairing V => (wUnit τ).natAbs) :=
        Finset.le_sup (f := fun τ : Pairing V => (wUnit τ).natAbs) (Finset.mem_univ σ)
      have hbound : -((wUnit σ).natAbs : ℤ) ≤ wUnit σ := by
        rw [Int.natCast_natAbs]; exact neg_abs_le (wUnit σ)
      have hm_le : m * (wUnit σ).natAbs ≤ C0 := by
        calc m * (wUnit σ).natAbs ≤ A * (wUnit σ).natAbs := Nat.mul_le_mul_right _ (le_of_lt hm_lt)
          _ ≤ C0 := Nat.mul_le_mul_left A habs
      have h1 : -((C0 : ℕ) : ℤ) ≤ (m : ℤ) * wUnit σ := by
        have h2 : -((m * (wUnit σ).natAbs : ℕ) : ℤ) ≤ (m : ℤ) * wUnit σ := by
          have hm0 : (0 : ℤ) ≤ (m : ℤ) := Nat.cast_nonneg m
          have hmul := mul_le_mul_of_nonneg_left hbound hm0
          rw [Int.natCast_natAbs] at hmul
          push_cast; linarith
        have h3 : ((m * (wUnit σ).natAbs : ℕ) : ℤ) ≤ (C0 : ℤ) := by exact_mod_cast hm_le
        linarith
      dsimp only [w, wFull]
      push_cast; linarith
    have hw_trans : ∀ S : Finset V, S.card = q → transCount w S = ((k * t0 : ℕ) : ℤ) := by
      intro S hS
      have hlin : transCount w S = (m : ℤ) * transCount wUnit S + ((C0 + d : ℕ) : ℤ) * transCount wFull S := by
        dsimp only [transCount, w]
        have h1 : ∀ σ : Pairing V, (if IsTransversal σ.1 S then (m : ℤ) * wUnit σ + ((C0 + d : ℕ) : ℤ) * wFull σ else 0) =
            (m : ℤ) * (if IsTransversal σ.1 S then wUnit σ else 0) +
            ((C0 + d : ℕ) : ℤ) * (if IsTransversal σ.1 S then wFull σ else 0) := by
          intro σ; split_ifs <;> ring
        simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hlin, hwUnit S hS, hwFull S hS]
      have h1 : (q.factorial : ℤ) = (t0 : ℤ) * (A : ℤ) := by exact_mod_cast hq_eq.symm
      rw [h1, hk_eq]
      push_cast; ring
    let wNat : Pairing V → ℕ := fun σ => (w σ).toNat
    have hwNat_eq : ∀ σ : Pairing V, (wNat σ : ℤ) = w σ := fun σ => Int.toNat_of_nonneg (hw_nonneg σ)
    let r : ℕ := ∑ σ : Pairing V, wNat σ
    have hr_int : (r : ℤ) = ∑ σ : Pairing V, w σ := by
      dsimp only [r]; push_cast; exact Finset.sum_congr rfl (fun σ _ => hwNat_eq σ)
    have hT_eq : (2 * q).choose q * (k * t0) = 2 ^ q * r := by
      have hdblT := double_count_trans hcardV w
      have hcut_card : (Finset.univ.filter (fun S : Finset V => S.card = q)).card = (2 * q).choose q := by
        have : Finset.univ.filter (fun S : Finset V => S.card = q) = Finset.powersetCard q (Finset.univ : Finset V) := by
          ext S; simp [Finset.mem_powersetCard]
        rw [this, Finset.card_powersetCard, Finset.card_univ, hcardV]
      rw [Finset.sum_congr rfl (fun S hS => hw_trans S (Finset.mem_filter.mp hS).2),
        Finset.sum_const, hcut_card, nsmul_eq_mul, ← hr_int] at hdblT
      exact_mod_cast hdblT
    have hct0 : c * t0 = 2 ^ (2 * j) * B := by
      have hv_sum : vq + c.factorization 2 = 2 * j := fact_q_two_eq q
      calc c * t0 = (2 ^ (c.factorization 2) * B) * 2 ^ vq := by rw [hc_eq]
        _ = (2 ^ (c.factorization 2) * 2 ^ vq) * B := by ring
        _ = 2 ^ (c.factorization 2 + vq) * B := by rw [← pow_add]
        _ = 2 ^ (2 * j) * B := by congr 2; omega
    have hratio : r * q.choose j = (B * k) * (2 * q).choose (2 * j) := by
      have hid := middle_transversal_identity q
      have hpos : 0 < 2 ^ q * 2 ^ (2 * j) := by positivity
      have hmul : (r * q.choose j) * (2 ^ q * 2 ^ (2 * j)) =
          ((B * k) * (2 * q).choose (2 * j)) * (2 ^ q * 2 ^ (2 * j)) := by
        calc (r * q.choose j) * (2 ^ q * 2 ^ (2 * j))
            = (2 ^ q * r) * q.choose j * 2 ^ (2 * j) := by ring
          _ = ((2 * q).choose q * (k * t0)) * q.choose j * 2 ^ (2 * j) := by rw [← hT_eq]
          _ = ((2 * q).choose q * q.choose j * 2 ^ (2 * j)) * (k * t0) := by ring
          _ = (2 ^ q * (2 * q).choose (2 * j) * c) * (k * t0) := by rw [hid]
          _ = 2 ^ q * (2 * q).choose (2 * j) * k * (c * t0) := by ring
          _ = 2 ^ q * (2 * q).choose (2 * j) * k * (2 ^ (2 * j) * B) := by rw [hct0]
          _ = ((B * k) * (2 * q).choose (2 * j)) * (2 ^ q * 2 ^ (2 * j)) := by ring
      exact Nat.eq_of_mul_eq_mul_right hpos hmul
    have hunif_layer := layer_uniform_of_trans_uniform hcardV w ((k * t0 : ℕ) : ℤ) hw_trans
    have hlayer_ge : ∀ X : Finset V, X.card % 2 = 0 → ((B * k : ℕ) : ℤ) ≤ layerCount w X := by
      intro X hXev
      set l := X.card / 2
      have hXl : X.card = 2 * l := by omega
      have hlq : l ≤ q := by
        have hle : X.card ≤ 2 * q := by rw [← hcardV]; exact Finset.card_le_univ X
        omega
      obtain ⟨cl, hcl⟩ := hunif_layer l
      have hdblL := double_count_layer hcardV w l
      have hLcard : (Finset.univ.filter (fun Y : Finset V => Y.card = 2 * l)).card = (2 * q).choose (2 * l) := by
        have : Finset.univ.filter (fun Y : Finset V => Y.card = 2 * l) =
            Finset.powersetCard (2 * l) (Finset.univ : Finset V) := by
          ext Y; simp [Finset.mem_powersetCard]
        rw [this, Finset.card_powersetCard, Finset.card_univ, hcardV]
      rw [Finset.sum_congr rfl (fun Y hY => hcl Y (Finset.mem_filter.mp hY).2),
        Finset.sum_const, hLcard, nsmul_eq_mul, ← hr_int] at hdblL
      rw [hcl X hXl]
      have hmax := choose_ratio_max q l hlq
      have hpos1 : (0 : ℤ) < ((2 * q).choose (2 * l) : ℤ) := by
        have : 0 < (2 * q).choose (2 * l) := Nat.choose_pos (by omega); exact_mod_cast this
      have hpos2 : (0 : ℤ) < (q.choose j : ℤ) := by
        have : 0 < q.choose j := Nat.choose_pos (by omega); exact_mod_cast this
      have hmul : ((B * k : ℕ) : ℤ) * (((2 * q).choose (2 * l) : ℤ) * (q.choose j : ℤ)) ≤
          cl * (((2 * q).choose (2 * l) : ℤ) * (q.choose j : ℤ)) := by
        have hmaxZ : ((2 * q).choose (2 * l) : ℤ) * (q.choose j : ℤ) ≤
            ((2 * q).choose (2 * j) : ℤ) * (q.choose l : ℤ) := by exact_mod_cast hmax
        have hratioZ : (r : ℤ) * (q.choose j : ℤ) = ((B * k : ℕ) : ℤ) * ((2 * q).choose (2 * j) : ℤ) := by
          exact_mod_cast hratio
        calc ((B * k : ℕ) : ℤ) * (((2 * q).choose (2 * l) : ℤ) * (q.choose j : ℤ))
            ≤ ((B * k : ℕ) : ℤ) * (((2 * q).choose (2 * j) : ℤ) * (q.choose l : ℤ)) :=
              mul_le_mul_of_nonneg_left hmaxZ (by positivity)
          _ = (((B * k : ℕ) : ℤ) * ((2 * q).choose (2 * j) : ℤ)) * (q.choose l : ℤ) := by ring
          _ = ((r : ℤ) * (q.choose j : ℤ)) * (q.choose l : ℤ) := by rw [← hratioZ]
          _ = ((q.choose l : ℤ) * (r : ℤ)) * (q.choose j : ℤ) := by ring
          _ = (((2 * q).choose (2 * l) : ℤ) * cl) * (q.choose j : ℤ) := by rw [← hdblL]
          _ = cl * (((2 * q).choose (2 * l) : ℤ) * (q.choose j : ℤ)) := by ring
      exact le_of_mul_le_mul_right hmul (mul_pos hpos1 hpos2)
    let idxType := Σ σ : Pairing V, Fin (wNat σ)
    have hidx_card : Fintype.card idxType = r := by
      dsimp only [idxType, r]; rw [Fintype.card_sigma]; simp
    let eIdx : Fin r ≃ idxType := (Fintype.equivFinOfCardEq hidx_card).symm
    let F : Fin r → Finset (Finset V) := fun i =>
      Finset.univ.filter (fun X : Finset V => Respects (eIdx i).1.1 X)
    refine ⟨r, F, ?_, ?_, hratio⟩
    · intro i
      refine ⟨fun X hX => respects_card_even hcardV (eIdx i).1 X (Finset.mem_filter.mp hX).2,
        fun X hX Y hY => ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            respects_inter (Finset.mem_filter.mp hX).2 (Finset.mem_filter.mp hY).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            respects_union (Finset.mem_filter.mp hX).2 (Finset.mem_filter.mp hY).2⟩⟩⟩
    · intro X hXev
      have hcov_eq : ((Finset.univ.filter (fun i : Fin r => X ∈ F i)).card : ℤ) = layerCount w X := by
        have hnat : (Finset.univ.filter (fun i : Fin r => X ∈ F i)).card =
            ∑ σ : Pairing V, if Respects σ.1 X then wNat σ else 0 := by
          have h1 : (Finset.univ.filter (fun i : Fin r => X ∈ F i)).card =
              (Finset.univ.filter (fun p : idxType => Respects p.1.1 X)).card := by
            refine Finset.card_bij (fun i _ => eIdx i) ?_ ?_ ?_
            · intro i hi
              simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
            · intro i1 _ i2 _ heq; exact eIdx.injective heq
            · intro p hp
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
              exact ⟨eIdx.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [F, hp]⟩, by simp⟩
          rw [h1, Finset.card_filter]
          rw [Fintype.sum_sigma]
          refine Finset.sum_congr rfl (fun σ _ => ?_)
          by_cases hR : Respects σ.1 X <;> simp [hR]
        rw [hnat]
        dsimp only [layerCount]
        push_cast
        refine Finset.sum_congr rfl (fun σ _ => by split_ifs <;> simp [hwNat_eq])
      have hle := hlayer_ge X hXev
      rw [← hcov_eq] at hle
      exact_mod_cast hle

end PEqualNP.Outside.L_pcx_594_aux

theorem PEqualNP.Outside.L_pcx_594 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ q : Nat, 2 ≤ q →
  let V := Fin (2*q)
  let j := q/2
  let c := (2*j).choose j
  let B := c / 2^(c.factorization 2)
  let attains := fun (b : Nat) =>
    ∃ (r : Nat) (F : Fin r → Finset (Finset V)),
      (∀ i, (∀ X ∈ F i, X.card % 2 = 0) ∧
        ∀ X ∈ F i, ∀ Y ∈ F i, X ∩ Y ∈ F i ∧ X ∪ Y ∈ F i) ∧
      (∀ X : Finset V, X.card % 2 = 0 →
        b ≤ (Finset.univ.filter (fun i => X ∈ F i)).card) ∧
      r * q.choose j = b * (2*q).choose (2*j)
  4^j ≤ (2*j+1)*(j+1)*B ∧
    (∀ b : Nat, 0 < b → attains b → B ∣ b) ∧
    ∃ N : Nat, ∀ b : Nat, N ≤ b → 0 < b → B ∣ b → attains b) := by
  intro q hq
  have h := PEqualNP.Outside.L_pcx_594_aux.main q hq
  dsimp only at h ⊢
  refine ⟨h.1, fun b hb hatt => h.2.1 b hb ?_, ?_⟩
  · rcases hatt with ⟨r, F, h1, h2, h3⟩
    exact ⟨r, F, fun i => ⟨(h1 i).1, fun X hX Y hY => by convert (h1 i).2 X hX Y hY⟩,
      fun X hX => by convert h2 X hX, h3⟩
  · rcases h.2.2 with ⟨N, hN⟩
    refine ⟨N, fun b hbN hbpos hBdiv => ?_⟩
    rcases hN b hbN hbpos hBdiv with ⟨r, F, h1, h2, h3⟩
    exact ⟨r, F, fun i => ⟨(h1 i).1, fun X hX Y hY => by convert (h1 i).2 X hX Y hY⟩,
      fun X hX => by convert h2 X hX, h3⟩

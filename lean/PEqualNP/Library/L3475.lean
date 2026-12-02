import Mathlib
import PEqualNP.Library.L3473

/-!
Row L-lib-3475 (clique floor arithmetic): for `5 ≤ k ≤ n`, with `l = Nat.sqrt (k - 1)`,
`L = Nat.log 2 n + 1` and `m = l! (3 l L)^l`, either case of the parametric bound gives
`(n / (16 k^3 L^2))^l ≤ s`.

Proof: write `Q = n / (16 k^3 L^2)`. Since `l! ≤ l^l`, `m ≤ (3 l^2 L)^l`, so
`Q^l m^2 ≤ (9 Q l^4 L^2)^l`, and `l^4 ≤ (k-1)^2 ≤ k^2` gives `9 Q l^4 L^2 k ≤ Q 16 k^3 L^2 ≤ n`.
First case: by `C(n,k) C(k,l+1) = C(n,l+1) C(n-l-1,k-l-1)` and row L-lib-3473,
`n^(l+1) ≤ k^(l+1) s m^2`, while `Q^l m^2 k^(l+1) ≤ n^l n`. Second case: `n < 2^L`, so
`Q^l m^2 ≤ n^l ≤ 2^(3 l L) ≤ s m^2`. Cancel `m^2` (and `k^(l+1)`), both positive.
-/

namespace PEqualNP.Library.Floor3475

/-- The common core: `Q^l (m m) ≤ (Q 9 l^4 L^2)^l` when `m ≤ (3 l^2 L)^l`. -/
theorem core (Q l L m : ℕ) (hm : m ≤ (3 * l ^ 2 * L) ^ l) :
    Q ^ l * (m * m) ≤ (Q * (9 * l ^ 4 * L ^ 2)) ^ l := by
  have h1 : m * m ≤ (3 * l ^ 2 * L) ^ l * (3 * l ^ 2 * L) ^ l := Nat.mul_le_mul hm hm
  calc Q ^ l * (m * m) ≤ Q ^ l * ((3 * l ^ 2 * L) ^ l * (3 * l ^ 2 * L) ^ l) :=
        Nat.mul_le_mul_left _ h1
    _ = (Q * (9 * l ^ 4 * L ^ 2)) ^ l := by
        rw [← mul_pow, ← mul_pow]; ring

end PEqualNP.Library.Floor3475

theorem PEqualNP.Library.L3475 : ∀ (n k s : ℕ), 5 ≤ k → k ≤ n →
  (n.choose k ≤ s * ((Nat.sqrt (k - 1)).factorial * (3 * Nat.sqrt (k - 1) * (Nat.log 2 n + 1)) ^ Nat.sqrt (k - 1) *
      ((Nat.sqrt (k - 1)).factorial * (3 * Nat.sqrt (k - 1) * (Nat.log 2 n + 1)) ^ Nat.sqrt (k - 1)) *
      (n - Nat.sqrt (k - 1) - 1).choose (k - Nat.sqrt (k - 1) - 1)) ∨
   2 ^ (1 + 3 * Nat.sqrt (k - 1) * (Nat.log 2 n + 1)) ≤
     2 * s * ((Nat.sqrt (k - 1)).factorial * (3 * Nat.sqrt (k - 1) * (Nat.log 2 n + 1)) ^ Nat.sqrt (k - 1) *
      ((Nat.sqrt (k - 1)).factorial * (3 * Nat.sqrt (k - 1) * (Nat.log 2 n + 1)) ^ Nat.sqrt (k - 1)))) →
  (n / (16 * k ^ 3 * (Nat.log 2 n + 1) ^ 2)) ^ Nat.sqrt (k - 1) ≤ s := by
  intro n k s hk hkn h
  have hl2 : 2 ≤ Nat.sqrt (k - 1) := Nat.le_sqrt.mpr (by omega)
  have hlsq : Nat.sqrt (k - 1) * Nat.sqrt (k - 1) ≤ k - 1 := Nat.sqrt_le (k - 1)
  have hnL : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hQ : n / (16 * k ^ 3 * (Nat.log 2 n + 1) ^ 2) * (16 * k ^ 3 * (Nat.log 2 n + 1) ^ 2) ≤ n :=
    Nat.div_mul_le_self _ _
  generalize Nat.sqrt (k - 1) = l at h hl2 hlsq ⊢
  generalize Nat.log 2 n + 1 = L at h hnL hQ ⊢
  generalize n / (16 * k ^ 3 * L ^ 2) = Q at hQ ⊢
  have hL1 : 1 ≤ L := by
    rcases Nat.eq_zero_or_pos L with h0 | h0
    · subst h0; simp at hnL; omega
    · exact h0
  have hmpos : 0 < l.factorial * (3 * l * L) ^ l :=
    Nat.mul_pos (Nat.factorial_pos l) (by positivity)
  have hmle : l.factorial * (3 * l * L) ^ l ≤ (3 * l ^ 2 * L) ^ l := by
    calc l.factorial * (3 * l * L) ^ l ≤ l ^ l * (3 * l * L) ^ l :=
          Nat.mul_le_mul_right _ (Nat.factorial_le_pow l)
      _ = (3 * l ^ 2 * L) ^ l := by rw [← mul_pow]; ring
  generalize l.factorial * (3 * l * L) ^ l = m at h hmpos hmle ⊢
  have hcore := PEqualNP.Library.Floor3475.core Q l L m hmle
  -- l^4 ≤ k^2
  have hl4 : l ^ 4 ≤ k ^ 2 := by
    have : l * l ≤ k := by omega
    calc l ^ 4 = (l * l) * (l * l) := by ring
      _ ≤ k * k := Nat.mul_le_mul this this
      _ = k ^ 2 := by ring
  have hA : Q * (9 * l ^ 4 * L ^ 2) * k ≤ n := by
    have h9 : 9 * l ^ 4 * k ≤ 16 * k ^ 3 := by
      have := Nat.mul_le_mul_right (9 * k) hl4
      nlinarith
    calc Q * (9 * l ^ 4 * L ^ 2) * k = Q * L ^ 2 * (9 * l ^ 4 * k) := by ring
      _ ≤ Q * L ^ 2 * (16 * k ^ 3) := Nat.mul_le_mul_left _ h9
      _ = Q * (16 * k ^ 3 * L ^ 2) := by ring
      _ ≤ n := hQ
  have hmm : 0 < m * m := Nat.mul_pos hmpos hmpos
  rcases h with h | h
  · -- first case
    have hj : l + 1 ≤ k := by
      have : l ≤ l * l := Nat.le_mul_self l
      omega
    have hr := PEqualNP.Library.L3473 n k (l + 1) hkn hj
    have hcm := Nat.choose_mul (n := n) (k := k) hj
    have e1 : n - (l + 1) = n - l - 1 := by omega
    have e2 : k - (l + 1) = k - l - 1 := by omega
    rw [e1, e2] at hcm
    have hc1 : 0 < k.choose (l + 1) := Nat.choose_pos hj
    have hc2 : 0 < (n - l - 1).choose (k - l - 1) := Nat.choose_pos (by omega)
    -- n^(l+1) ≤ k^(l+1) * (s*(m*m))
    have hmain : n ^ (l + 1) ≤ k ^ (l + 1) * (s * (m * m)) := by
      have step : n ^ (l + 1) * (k.choose (l + 1) * (n - l - 1).choose (k - l - 1))
          ≤ k ^ (l + 1) * (s * (m * m)) * (k.choose (l + 1) * (n - l - 1).choose (k - l - 1)) := by
        calc n ^ (l + 1) * (k.choose (l + 1) * (n - l - 1).choose (k - l - 1))
            = (n ^ (l + 1) * k.choose (l + 1)) * (n - l - 1).choose (k - l - 1) := by ring
          _ ≤ (k ^ (l + 1) * n.choose (l + 1)) * (n - l - 1).choose (k - l - 1) :=
              Nat.mul_le_mul_right _ hr
          _ = k ^ (l + 1) * (n.choose k * k.choose (l + 1)) := by rw [hcm]; ring
          _ ≤ k ^ (l + 1) * ((s * (m * m) * (n - l - 1).choose (k - l - 1)) * k.choose (l + 1)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by simpa [mul_assoc] using h))
          _ = k ^ (l + 1) * (s * (m * m)) * (k.choose (l + 1) * (n - l - 1).choose (k - l - 1)) := by
              ring
      exact Nat.le_of_mul_le_mul_right step (Nat.mul_pos hc1 hc2)
    have hkpos : 0 < k ^ (l + 1) := by positivity
    have hleft : Q ^ l * (m * m) * k ^ (l + 1) ≤ n ^ (l + 1) := by
      calc Q ^ l * (m * m) * k ^ (l + 1) ≤ (Q * (9 * l ^ 4 * L ^ 2)) ^ l * k ^ (l + 1) :=
            Nat.mul_le_mul_right _ hcore
        _ = (Q * (9 * l ^ 4 * L ^ 2) * k) ^ l * k := by rw [mul_pow, pow_succ]; ring
        _ ≤ n ^ l * n := Nat.mul_le_mul (Nat.pow_le_pow_left hA l) hkn
        _ = n ^ (l + 1) := by rw [pow_succ]
    have : Q ^ l * (m * m) * k ^ (l + 1) ≤ s * (m * m) * k ^ (l + 1) := by
      calc Q ^ l * (m * m) * k ^ (l + 1) ≤ n ^ (l + 1) := hleft
        _ ≤ k ^ (l + 1) * (s * (m * m)) := hmain
        _ = s * (m * m) * k ^ (l + 1) := by ring
    exact Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_right this hkpos) hmm
  · -- second case
    have h2 : 2 ^ (3 * l * L) ≤ s * (m * m) := by
      have e : 2 ^ (1 + 3 * l * L) = 2 * 2 ^ (3 * l * L) := by rw [pow_add, pow_one]
      rw [e] at h
      have : 2 * 2 ^ (3 * l * L) ≤ 2 * (s * (m * m)) := by
        calc 2 * 2 ^ (3 * l * L) ≤ 2 * s * (m * m) := h
          _ = 2 * (s * (m * m)) := by ring
      omega
    have hA' : Q * (9 * l ^ 4 * L ^ 2) ≤ n := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hA
    have : Q ^ l * (m * m) ≤ s * (m * m) := by
      calc Q ^ l * (m * m) ≤ (Q * (9 * l ^ 4 * L ^ 2)) ^ l := hcore
        _ ≤ n ^ l := Nat.pow_le_pow_left hA' l
        _ ≤ (2 ^ L) ^ l := Nat.pow_le_pow_left hnL.le l
        _ = 2 ^ (L * l) := by rw [← pow_mul]
        _ ≤ 2 ^ (3 * l * L) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
        _ ≤ s * (m * m) := h2
    exact Nat.le_of_mul_le_mul_right this hmm

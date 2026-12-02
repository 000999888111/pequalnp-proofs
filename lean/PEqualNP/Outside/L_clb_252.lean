import Mathlib

namespace PEqualNP.Outside.L_clb_252_aux

lemma succ_sq_le_two_pow (n : ℕ) (hn : 8 ≤ n) : (n + 1) ^ 2 ≤ 2 ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : 8 ≤ n
    · have hn2 : 2 ^ 2 ≤ n ^ 2 := pow_le_pow_left' (by omega : 2 ≤ n) 2
      calc
        (n + 1 + 1) ^ 2 ≤ 2 * (n + 1) ^ 2 := by nlinarith
        _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left _ (ih h)
        _ = 2 ^ (n + 1) := by rw [pow_succ, Nat.mul_comm]
    · have hn' : n = 7 := by omega
      subst n
      decide

lemma log_succ_sq_le (m : ℕ) (hm : 16384 ≤ m) : (Nat.log 2 m + 1) ^ 2 ≤ m := by
  have hl : 14 ≤ Nat.log 2 m :=
    Nat.le_log_of_pow_le (by decide) (show 2 ^ 14 ≤ m from hm)
  exact (succ_sq_le_two_pow _ (by omega)).trans (Nat.pow_log_le_self 2 (by omega))

end PEqualNP.Outside.L_clb_252_aux

theorem PEqualNP.Outside.L_clb_252 :
    ∀ c : ℕ, ∃ v0 : ℕ, ∀ v : ℕ, v0 ≤ v → let m := Nat.log 2 v; let k := m ^ 2 + 1; let T := m - 9 * (Nat.log 2 m + 1); let w := v / 2 ^ T; 5 ≤ k ∧ T ≤ m ∧ 0 < T ∧ v ^ c + 3 * T < (w / (16 * k ^ 3 * (Nat.log 2 w + 1) ^ 2)) ^ Nat.sqrt (k - 1) := by
  intro c
  let M := max 16384 (2 ^ (c + 2))
  refine ⟨2 ^ M, ?_⟩
  intro v hv
  let m := Nat.log 2 v
  let B := Nat.log 2 m + 1
  let k := m ^ 2 + 1
  let T := m - 9 * B
  let w := v / 2 ^ T
  let D := 16 * k ^ 3 * (Nat.log 2 w + 1) ^ 2
  change 5 ≤ k ∧ T ≤ m ∧ 0 < T ∧ v ^ c + 3 * T < (w / D) ^ Nat.sqrt (k - 1)
  have hM : M ≤ m := Nat.le_log_of_pow_le (by decide) hv
  have hm : 16384 ≤ m := (le_max_left _ _).trans hM
  have hc : 2 ^ (c + 2) ≤ m := (le_max_right _ _).trans hM
  have hc' : c ≤ m := by
    have h := Nat.lt_two_pow_self (n := c + 2)
    omega
  have hBsq : B ^ 2 ≤ m := L_clb_252_aux.log_succ_sq_le m hm
  have hB : 15 ≤ B := by
    have h : 14 ≤ Nat.log 2 m := Nat.le_log_of_pow_le (by decide) (show 2 ^ 14 ≤ m from hm)
    dsimp [B]
    omega
  have hcut : 9 * B < m := calc
    9 * B < B * B := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    _ = B ^ 2 := (pow_two B).symm
    _ ≤ m := hBsq
  have hsplit : 9 * B + T = m := by
    dsimp [T]
    omega
  have hv0 : v ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by positivity) hv)
  have hvhi : v < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) v
  have hwlo : 2 ^ (9 * B) ≤ w := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < (2 : ℕ) ^ T)).2
    rw [← pow_add, hsplit]
    exact Nat.pow_log_le_self 2 hv0
  have hwhi : w < 2 ^ (9 * B + 1) := by
    apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < (2 : ℕ) ^ T)).2
    rw [← pow_add, show 9 * B + 1 + T = m + 1 by omega]
    exact hvhi
  have hlogw : Nat.log 2 w = 9 * B := by
    have hlo := Nat.le_log_of_pow_le (by decide) hwlo
    have hw0 : w ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by positivity) hwlo)
    have hhi := Nat.log_lt_of_lt_pow hw0 hwhi
    omega
  have hwm : m ^ 9 ≤ w := calc
    m ^ 9 ≤ (2 ^ B) ^ 9 := pow_le_pow_left' (Nat.lt_pow_succ_log_self (by decide) m).le 9
    _ = 2 ^ (9 * B) := by rw [← pow_mul, Nat.mul_comm B 9]
    _ ≤ w := hwlo
  have hmsq : 2 ^ 2 ≤ m ^ 2 := pow_le_pow_left' (by omega : 2 ≤ m) 2
  have hk : k ≤ 2 * m ^ 2 := by
    dsimp [k]
    omega
  have hD : D ≤ m ^ 8 := calc
    D ≤ 16 * (2 * m ^ 2) ^ 3 * (10 * B) ^ 2 := by
      have hl : Nat.log 2 w + 1 ≤ 10 * B := by rw [hlogw]; omega
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (pow_le_pow_left' hk 3)) (pow_le_pow_left' hl 2)
    _ = 12800 * m ^ 6 * B ^ 2 := by ring
    _ ≤ 12800 * m ^ 6 * m := Nat.mul_le_mul_left _ hBsq
    _ ≤ m * m ^ 6 * m :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ = m ^ 8 := by ring
  have hbase : m ≤ w / D := by
    apply (Nat.le_div_iff_mul_le (by dsimp [D]; positivity)).2
    calc
      m * D ≤ m * m ^ 8 := Nat.mul_le_mul_left _ hD
      _ = m ^ 9 := by ring
      _ ≤ w := hwm
  refine ⟨?_, Nat.sub_le _ _, ?_, ?_⟩
  · dsimp [k]
    omega
  · dsimp [T]
    omega
  · have hsqrt : Nat.sqrt (k - 1) = m := by simp [k, pow_two]
    rw [hsqrt]
    let E := c * m + (m + 2)
    have hvpow : v ^ c ≤ 2 ^ E := calc
      v ^ c ≤ (2 ^ (m + 1)) ^ c := pow_le_pow_left' hvhi.le c
      _ = 2 ^ ((m + 1) * c) := (pow_mul 2 (m + 1) c).symm
      _ ≤ 2 ^ E := by
        apply pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2)
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm m c]
        dsimp [E]
        omega
    have hTpow : 3 * T < 2 ^ E := calc
      3 * T ≤ 3 * m := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ < 4 * 2 ^ m := by
        have h := Nat.lt_two_pow_self (n := m)
        omega
      _ = 2 ^ (m + 2) := by rw [pow_add, Nat.mul_comm]; rfl
      _ ≤ 2 ^ E := pow_le_pow_right₀ (by decide) (by dsimp [E]; omega)
    calc
      v ^ c + 3 * T < 2 ^ E + 2 ^ E := Nat.add_lt_add_of_le_of_lt hvpow hTpow
      _ = 2 ^ (E + 1) := by rw [pow_succ]; ring
      _ ≤ 2 ^ ((c + 2) * m) := by
        apply pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2)
        rw [Nat.add_mul]
        dsimp [E]
        omega
      _ = (2 ^ (c + 2)) ^ m := pow_mul 2 (c + 2) m
      _ ≤ (w / D) ^ m := pow_le_pow_left' (hc.trans hbase) m

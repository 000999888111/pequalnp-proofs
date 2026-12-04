import PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297.ArithA
namespace PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297
lemma q_lt_L {t : ℕ} (ht : 1 ≤ t) : qVal t < LVal t := by
  have := L_ge_two ht
  dsimp [qVal]; omega

lemma ext_deg_sum_hi {t : ℕ} (ht : 1 ≤ t) : 2 * qVal t - 1 + 5 * dVal t = DVal t := by
  have h1 := core_plus_ext ht
  have h2 := three_L_eq ht
  have h3 := two_q_eq ht
  have h4 := n_mod_four t
  have h5 := three_L_mod_four ht
  have hq := q_lt_L ht
  have hd := d_ge_three ht
  have hL := L_ge_two ht
  dsimp [DVal]; omega

lemma ext_deg_sum_lo {t : ℕ} (ht : 1 ≤ t) : 2 * qVal t + (5 * dVal t - 1) = DVal t := by
  have h := ext_deg_sum_hi ht; have hd := d_ge_three ht; have hq := h_lt_q ht; omega

lemma total_cross_eq {t : ℕ} (ht : 1 ≤ t) :
    10 * dCEVal t = rVal t * (5 * dVal t) + (MVal t - rVal t) * (5 * dVal t - 1) := by
  have hd := d_ge_three ht
  have hn := n_eq_61_dd t
  have hnm := n_mod_four t
  have hr := r_lt_M ht
  have h2D : 2 * DVal t = 61 * dVal t * dVal t - 1 := by dsimp [DVal]; omega
  have hle : 10 * dVal t - 6 ≤ DVal t := by
    have : 61 * dVal t * dVal t ≥ 61 * 3 * dVal t := by nlinarith
    omega
  have hbig : 20 * dVal t ≤ 61 * dVal t * dVal t := by nlinarith
  have h2dCE : 2 * dCEVal t = 61 * dVal t * dVal t - 20 * dVal t + 11 := by
    dsimp [dCEVal]; omega
  have h10 : 10 * dCEVal t = 5 * (2 * dCEVal t) := by ring
  rw [h10, h2dCE, rVal, MVal]
  zify [show 10 ≤ 61 * dVal t by omega, show 1 ≤ 5 * dVal t by omega,
    show 11 * dVal t + 45 ≤ 61 * dVal t - 10 by omega,
    show 20 * dVal t ≤ 61 * dVal t * dVal t by nlinarith]
  ring

lemma add_mod_self (a m : ℕ) : (a + m) % m = a % m := by
  rw [Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod]

lemma mod_sub_add_cancel {m a k : ℕ} (ha : a < m) (hk : k < m) :
    ((a + k) % m + m - a) % m = k := by
  by_cases hlt : a + k < m
  · rw [Nat.mod_eq_of_lt hlt, show a + k + m - a = k + m by omega, add_mod_self, Nat.mod_eq_of_lt hk]
  · have inner : a + k - m < m := by omega
    rw [show a + k = (a + k - m) + m by omega, add_mod_self, Nat.mod_eq_of_lt inner,
      show a + k - m + m - a = k by omega, Nat.mod_eq_of_lt hk]

lemma mod_add_sub_cancel {m a b : ℕ} (ha : a < m) (hb : b < m) :
    (a + (b + m - a) % m) % m = b := by
  by_cases hle : a ≤ b
  · rw [show b + m - a = (b - a) + m by omega, add_mod_self, Nat.mod_eq_of_lt (show b - a < m by omega),
      show a + (b - a) = b by omega, Nat.mod_eq_of_lt hb]
  · rw [Nat.mod_eq_of_lt (show b + m - a < m by omega), show a + (b + m - a) = b + m by omega,
      add_mod_self, Nat.mod_eq_of_lt hb]

lemma mod_sub_self_cancel {m r k : ℕ} (hr : r < m) (hk : k < m) :
    (r + m - (r + m - k) % m) % m = k := by
  by_cases hkr : k ≤ r
  · rw [show r + m - k = (r - k) + m by omega, add_mod_self, Nat.mod_eq_of_lt (show r - k < m by omega),
      show r + m - (r - k) = k + m by omega, add_mod_self, Nat.mod_eq_of_lt hk]
  · rw [Nat.mod_eq_of_lt (show r + m - k < m by omega), show r + m - (r + m - k) = k by omega, Nat.mod_eq_of_lt hk]


end PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297

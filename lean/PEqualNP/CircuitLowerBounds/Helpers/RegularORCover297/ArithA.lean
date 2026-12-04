import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

namespace PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297


def dVal (t : ℕ) : ℕ := 3 ^ t
def d3Val (t : ℕ) : ℕ := 3 ^ (t - 1)
def nVal (t : ℕ) : ℕ := 61 * 9 ^ t
def MVal (t : ℕ) : ℕ := 61 * dVal t - 10
def LVal (t : ℕ) : ℕ := d3Val t * MVal t
def qVal (t : ℕ) : ℕ := (3 * LVal t + 1) / 4
def rVal (t : ℕ) : ℕ := 11 * dVal t + 45
def hVal (t : ℕ) : ℕ := d3Val t * (rVal t / 2)
def DVal (t : ℕ) : ℕ := (nVal t - 1) / 2
def dCEVal (t : ℕ) : ℕ := DVal t - (10 * dVal t - 6)

lemma d_eq_three_d3 {t : ℕ} (ht : 1 ≤ t) : dVal t = 3 * d3Val t := by
  cases t with
  | zero => omega
  | succ k => simp [dVal, d3Val, pow_succ, mul_comm]

lemma d3_pos (t : ℕ) : 1 ≤ d3Val t := Nat.one_le_pow _ _ (by omega)

lemma d_ge_three {t : ℕ} (ht : 1 ≤ t) : 3 ≤ dVal t := by
  have := d_eq_three_d3 ht; have := d3_pos t; omega

lemma d_odd (t : Nat) : dVal t % 2 = 1 := by
  induction t with
  | zero => decide
  | succ k ih =>
    change 3 ^ k % 2 = 1 at ih
    change (3 ^ k * 3) % 2 = 1
    rw [Nat.mul_mod, ih]

lemma nine_pow_eq (t : ℕ) : 9 ^ t = dVal t * dVal t := by
  rw [show (9 : ℕ) = 3 * 3 by rfl, mul_pow]; rfl

lemma n_eq_61_dd (t : ℕ) : nVal t = 61 * dVal t * dVal t := by
  rw [nVal, nine_pow_eq]; ring

lemma n_mod_four (t : ℕ) : nVal t % 4 = 1 := by
  have ho : dVal t % 2 = 1 := d_odd t
  have hsq : (dVal t * dVal t) % 4 = 1 := by
    have : dVal t = 2 * (dVal t / 2) + 1 := by omega
    rw [this]; ring_nf; omega
  rw [nVal, nine_pow_eq]; omega

lemma core_plus_ext {t : ℕ} (ht : 1 ≤ t) : 10 * dVal t + dVal t * MVal t = nVal t := by
  have hd : 3 ≤ dVal t := d_ge_three ht
  rw [n_eq_61_dd, MVal]
  zify [show 10 ≤ 61 * dVal t by omega]
  ring

lemma three_L_eq {t : ℕ} (ht : 1 ≤ t) : 3 * LVal t = dVal t * MVal t := by
  rw [LVal, ← mul_assoc, ← d_eq_three_d3 ht]

lemma three_L_mod_four {t : ℕ} (ht : 1 ≤ t) : (3 * LVal t + 1) % 4 = 0 := by
  have h1 := core_plus_ext ht
  have h2 := three_L_eq ht
  have h3 := n_mod_four t
  have h4 := d_odd t
  omega

lemma two_q_eq {t : ℕ} (ht : 1 ≤ t) : 2 * qVal t = (3 * LVal t + 1) / 2 := by
  have h := three_L_mod_four ht
  dsimp [qVal]; omega

lemma r_even (t : ℕ) : rVal t % 2 = 0 := by
  have := d_odd t; dsimp [rVal]; omega

lemma two_h_eq (t : ℕ) : 2 * hVal t = d3Val t * rVal t := by
  have hev := r_even t
  dsimp [hVal]
  have : 2 * (rVal t / 2) = rVal t := by omega
  calc 2 * (d3Val t * (rVal t / 2)) = d3Val t * (2 * (rVal t / 2)) := by ring
    _ = d3Val t * rVal t := by rw [this]

lemma r_lt_M {t : ℕ} (ht : 1 ≤ t) : rVal t < MVal t := by
  have hd := d_ge_three ht; dsimp [rVal, MVal]; omega

lemma two_h_lt_L {t : ℕ} (ht : 1 ≤ t) : 2 * hVal t < LVal t := by
  rw [two_h_eq, LVal]
  exact Nat.mul_lt_mul_of_pos_left (r_lt_M ht) (d3_pos t)

lemma h_lt_q {t : ℕ} (ht : 1 ≤ t) : hVal t < qVal t := by
  have := two_h_lt_L ht
  have := three_L_mod_four ht
  dsimp [qVal]
  omega

lemma L_ge_two {t : ℕ} (ht : 1 ≤ t) : 2 ≤ LVal t := by
  have hd := d_ge_three ht
  have hm : 2 ≤ MVal t := by dsimp [MVal]; omega
  simpa [LVal] using Nat.mul_le_mul (d3_pos t) hm


end PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297

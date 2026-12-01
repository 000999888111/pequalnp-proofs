import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_033

open Polynomial Finset

noncomputable def S (k : ℕ) : Polynomial ℤ :=
  ∑ j ∈ range k, C ((Nat.choose (k + j - 1) j : ℕ) : ℤ) * X ^ j

noncomputable def F (k : ℕ) : Polynomial ℤ :=
  1 - (1 - X) ^ k * S k

lemma S_natDegree (k : ℕ) (hk : 1 ≤ k) : (S k).natDegree ≤ k - 1 := by
  refine (natDegree_sum_le _ _).trans ?_
  refine Finset.sup_le fun j hj => ?_
  have hj' : j < k := mem_range.1 hj
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

lemma F_natDegree (k : ℕ) (hk : 1 ≤ k) : (F k).natDegree ≤ 2 * k - 1 := by
  unfold F
  refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
  refine (natDegree_mul_le).trans ?_
  have h1 : ((1 - X : Polynomial ℤ) ^ k).natDegree ≤ k := by
    refine (natDegree_pow_le).trans ?_
    have : (1 - X : Polynomial ℤ).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
    nlinarith
  have h2 := S_natDegree k hk
  omega

lemma F_eval_sub_one (m k : ℕ) (x : ℤ) (hx : (m : ℤ) ∣ x - 1) :
    (m : ℤ) ^ k ∣ (F k).eval x - 1 := by
  unfold F
  simp only [eval_sub, eval_one, eval_mul, eval_pow, eval_X]
  have h1 : (m : ℤ) ^ k ∣ (1 - x) ^ k := by
    have : (m : ℤ) ∣ 1 - x := by
      rcases hx with ⟨q, hq⟩
      exact ⟨-q, by linarith⟩
    exact pow_dvd_pow_of_dvd this k
  rcases h1 with ⟨q, hq⟩
  refine ⟨-q * (S k).eval x, ?_⟩
  rw [hq]
  ring

lemma F_eval_zero (k : ℕ) (hk : 1 ≤ k) : (F k).eval 0 = 0 := by
  unfold F S
  simp only [eval_sub, eval_one, eval_mul, eval_pow, eval_X, sub_zero, one_pow, one_mul]
  change 1 - (evalRingHom 0) (∑ j ∈ range k, C ((Nat.choose (k + j - 1) j : ℕ) : ℤ) * X ^ j) = 0
  rw [map_sum, Finset.sum_eq_single 0]
  · simp
  · intro j _ hj; simp [zero_pow hj]
  · intro h; simp [show k ≠ 0 by omega] at h

lemma X_pow_dvd_of_deriv {P : Polynomial ℤ} {k : ℕ} (hk : 1 ≤ k)
    (h0 : P.eval 0 = 0) (hd : X ^ (k - 1) ∣ derivative P) : X ^ k ∣ P := by
  rw [X_pow_dvd_iff]
  intro i hi
  cases i with
  | zero => rw [coeff_zero_eq_eval_zero]; exact h0
  | succ i' =>
    have hd' := (X_pow_dvd_iff.1 hd) i' (by omega)
    rw [coeff_derivative] at hd'
    have hne : ((i' + 1 : ℕ) : ℤ) ≠ 0 := by positivity
    exact (mul_eq_zero.1 hd').resolve_right hne

lemma S_deriv_dvd (k : ℕ) (hk : 1 ≤ k) :
    X ^ (k - 1) ∣ (1 - X) * derivative (S k) - C (k : ℤ) * S k := by
  rw [X_pow_dvd_iff]
  intro i hi
  rw [coeff_sub]
  simp [S, sub_mul, derivative_X_pow, Finset.mul_sum, coeff_X_pow]
  have hsum1 : ∀ m, (∑ j ∈ range k, if m = j - 1 then ((Nat.choose (k + j - 1) j : ℕ) : ℤ) * (j : ℤ) else 0) =
      if m + 1 < k then ((Nat.choose (k + m) (m + 1) : ℕ) : ℤ) * ((m + 1 : ℕ) : ℤ) else 0 := by
    intro m
    split_ifs with hm
    · rw [Finset.sum_eq_single (m + 1)]
      · simp
      · intro j _ hj
        split_ifs with hjm
        · have : j = 0 := by omega
          simp [this]
        · rfl
      · intro h; exact absurd (mem_range.2 hm) h
    · rw [Finset.sum_eq_zero]
      intro j hj; have := mem_range.1 hj
      split_ifs with hjm
      · have : j = 0 := by omega
        simp [this]
      · rfl
  rw [hsum1 i]
  cases i with
  | zero =>
    simp only [Nat.zero_add, show 1 < k by omega, show (0 : ℕ) < k by omega, ite_true]
    simp
  | succ m =>
    simp [coeff_X_mul, coeff_X_pow]
    rw [hsum1 m]
    have hid : (m + 2) * Nat.choose (k + m + 1) (m + 2) = (k + m + 1) * Nat.choose (k + m) (m + 1) := by
      have := Nat.add_one_mul_choose_eq (k + m) (m + 1)
      linarith
    have h1 : m + 1 + 1 < k := by omega
    have h3 : m + 1 < k := by omega
    simp only [h1, h3, ite_true]
    have hid' : ((m + 2 : ℕ) : ℤ) * ((Nat.choose (k + m + 1) (m + 2) : ℕ) : ℤ) =
        ((k + m + 1 : ℕ) : ℤ) * ((Nat.choose (k + m) (m + 1) : ℕ) : ℤ) := by exact_mod_cast hid
    rw [show k + (m + 1) = k + m + 1 by omega, show m + 1 + 1 = m + 2 by omega]
    push_cast at hid' ⊢
    linarith

lemma F_deriv_dvd (k : ℕ) (hk : 1 ≤ k) : X ^ (k - 1) ∣ derivative (F k) := by
  unfold F
  rw [derivative_sub, derivative_one, zero_sub, derivative_mul, derivative_pow]
  have hd : derivative (1 - X : Polynomial ℤ) = -1 := by simp
  rw [hd, show (1 - X : Polynomial ℤ) ^ k = (1 - X) ^ (k - 1) * (1 - X) by
    rw [← pow_succ, show k - 1 + 1 = k by omega]]
  have hS := S_deriv_dvd k hk
  rcases hS with ⟨Q, hQ⟩
  refine ⟨-(1 - X) ^ (k - 1) * Q, ?_⟩
  linear_combination -(1 - X) ^ (k - 1) * hQ

lemma X_pow_dvd_F (k : ℕ) (hk : 1 ≤ k) : X ^ k ∣ F k :=
  X_pow_dvd_of_deriv hk (F_eval_zero k hk) (F_deriv_dvd k hk)

end PEqualNP.Outside.L_clb_033

theorem PEqualNP.Outside.L_clb_033 : ∀ m k : ℕ, 1 ≤ k → ∃ F : Polynomial ℤ, F.natDegree ≤ 2 * k - 1 ∧ ∀ x : ℤ, ((m : ℤ) ∣ x → (m : ℤ) ^ k ∣ F.eval x) ∧ ((m : ℤ) ∣ x - 1 → (m : ℤ) ^ k ∣ F.eval x - 1) := by
  intro m k hk
  refine ⟨PEqualNP.Outside.L_clb_033.F k, PEqualNP.Outside.L_clb_033.F_natDegree k hk, fun x => ⟨fun hx => ?_, fun hx => PEqualNP.Outside.L_clb_033.F_eval_sub_one m k x hx⟩⟩
  obtain ⟨Q, hQ⟩ := PEqualNP.Outside.L_clb_033.X_pow_dvd_F k hk
  rw [hQ, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hx k) _

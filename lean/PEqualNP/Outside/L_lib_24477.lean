import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24477 : (
  ∀ (p t : ℝ) (y : ℕ), 0 < p → p < 1 → 0 ≤ t → 1 ≤ y →
    t ^ y * p ^ (t / 2) ≤ (2 * (y : ℝ) / (Real.exp 1 * Real.log (1 / p))) ^ y
  ) := by
  intro p t y hp hp1 ht hy
  have hypos : (0 : ℝ) < y := by exact_mod_cast hy
  have hyne : (y : ℝ) ≠ 0 := ne_of_gt hypos
  let L := Real.log (1 / p)
  have hL : 0 < L := Real.log_pos (by simpa using (one_lt_one_div hp hp1))
  have hLne : L ≠ 0 := ne_of_gt hL
  have hlog : Real.log p = -L := by simp [L, Real.log_div, hp.ne']
  let u := t * L / (2 * (y : ℝ))
  let A := 2 * (y : ℝ) / L
  have hA : 0 < A := div_pos (by positivity) hL
  have hAu : A * u = t := by dsimp [A, u]; field_simp
  have hexp : u * Real.exp (-u) ≤ Real.exp (-1) := by
    have h := Real.add_one_le_exp (u - 1)
    have hm := mul_le_mul_of_nonneg_right h (Real.exp_nonneg (-u))
    have he : Real.exp (u - 1) * Real.exp (-u) = Real.exp (-1) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [he] at hm
    nlinarith
  have hb : t * Real.exp (-u) ≤ 2 * (y : ℝ) / (Real.exp 1 * L) := by
    have hm := mul_le_mul_of_nonneg_left hexp (le_of_lt hA)
    rw [← mul_assoc, hAu] at hm
    calc
      t * Real.exp (-u) ≤ A * Real.exp (-1) := hm
      _ = 2 * (y : ℝ) / (Real.exp 1 * L) := by
        rw [Real.exp_neg]; dsimp [A]; ring
  have hpow := pow_le_pow_left₀ (show 0 ≤ t * Real.exp (-u) by positivity) hb y
  rw [mul_pow] at hpow
  have heq : (Real.exp (-u)) ^ y = p ^ (t / 2) := by
    rw [← Real.exp_nat_mul, Real.rpow_def_of_pos hp, hlog]
    congr 1
    dsimp [u]
    field_simp
    <;> ring
  rw [heq] at hpow
  exact hpow

import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_149_aux

theorem s_add (a b : ℕ) :
    (Nat.digits 2 (a + b)).sum ≤ (Nat.digits 2 a).sum + (Nat.digits 2 b).sum := by
  have ha := Nat.prime_two.sub_one_mul_multiplicity_factorial (n := a)
  have hb := Nat.prime_two.sub_one_mul_multiplicity_factorial (n := b)
  have hab := Nat.prime_two.sub_one_mul_multiplicity_factorial (n := a + b)
  norm_num at ha hb hab
  have hf : FiniteMultiplicity 2 (a + b).factorial :=
    Nat.finiteMultiplicity_iff.2 ⟨by norm_num, Nat.factorial_pos _⟩
  have hdvd : 2 ^ (multiplicity 2 a.factorial + multiplicity 2 b.factorial) ∣ (a + b).factorial := by
    rw [pow_add]
    exact (mul_dvd_mul (pow_multiplicity_dvd _ _) (pow_multiplicity_dvd _ _)).trans
      (Nat.factorial_mul_factorial_dvd_factorial_add a b)
  have hle := hf.le_multiplicity_of_pow_dvd hdvd
  have h1 := Nat.digit_sum_le 2 a
  have h2 := Nat.digit_sum_le 2 b
  have h3 := Nat.digit_sum_le 2 (a + b)
  omega

theorem s_two_mul (n : ℕ) : (Nat.digits 2 (2 * n)).sum = (Nat.digits 2 n).sum := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [Nat.digits_def' (by norm_num) (by omega)]
    simp

theorem s_mul_pow (m j : ℕ) : (Nat.digits 2 (m * 2 ^ j)).sum ≤ m := by
  induction j with
  | zero => simpa using Nat.digit_sum_le 2 m
  | succ j ih =>
    rw [pow_succ, ← mul_assoc, mul_comm _ 2, s_two_mul]
    exact ih

theorem s_sum {ι : Type} (s : Finset ι) (f : ι → ℕ) :
    (Nat.digits 2 (∑ i ∈ s, f i)).sum ≤ ∑ i ∈ s, (Nat.digits 2 (f i)).sum := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (s_add _ _).trans (Nat.add_le_add_left ih _)

end PEqualNP.Outside.L_gct_149_aux

open PEqualNP.Outside.L_gct_149_aux in
theorem PEqualNP.Outside.L_gct_149 : ∀ (n : ℕ) (α : Fin n → ℕ), (Nat.digits 2 (∑ j, α j * 2 ^ (j : ℕ))).sum ≤ ∑ j, α j ∧ 2 * ∑ j, α j * 2 ^ (j : ℕ) ≤ (∑ j, α j) * 2 ^ n := by
  intro n α
  refine ⟨(s_sum _ _).trans (Finset.sum_le_sum fun j _ => s_mul_pow _ _), ?_⟩
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  have hj : 2 * 2 ^ (j : ℕ) ≤ 2 ^ n := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by norm_num) j.isLt
  calc 2 * (α j * 2 ^ (j : ℕ)) = α j * (2 * 2 ^ (j : ℕ)) := by ring
    _ ≤ α j * 2 ^ n := Nat.mul_le_mul_left _ hj

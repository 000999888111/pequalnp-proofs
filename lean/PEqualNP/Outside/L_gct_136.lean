import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_136

open Finset in
lemma dec (s : Finset ℕ) (t : ℕ → ℕ → ℂ) (hR : ∀ i ∈ s, ∑ j ∈ s, t i j = 0)
    (hC : ∀ j ∈ s, ∑ i ∈ s, t i j = 0) (hQ : ∑ i ∈ s, ∑ j ∈ s, t i j * t i j = 0) :
    (∑ i ∈ s, ∑ k ∈ s, ∑ j ∈ s, ∑ l ∈ s, if i = k ∨ j = l then 0 else t i j * t k l) = 0 := by
  have e : ∀ i k j l : ℕ, (if i = k ∨ j = l then (0 : ℂ) else t i j * t k l)
      = t i j * t k l - (if i = k then t i j * t k l else 0) - (if j = l then t i j * t k l else 0)
        + (if i = k then (if j = l then t i j * t k l else 0) else 0) := by
    intro i k j l
    by_cases h1 : i = k <;> by_cases h2 : j = l <;> simp [h1, h2]
  have hA : ∑ i ∈ s, ∑ k ∈ s, ∑ j ∈ s, ∑ l ∈ s, t i j * t k l = 0 := by
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun k hk => ?_
    rw [← Finset.sum_mul_sum, hR i hi, zero_mul]
  have hB : ∑ i ∈ s, ∑ k ∈ s, ∑ j ∈ s, ∑ l ∈ s, (if i = k then t i j * t k l else 0) = 0 := by
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun k hk => ?_
    by_cases h1 : i = k
    · simp only [h1, if_true]
      rw [← Finset.sum_mul_sum, hR k hk, zero_mul]
    · simp [h1]
  have hC' : ∑ i ∈ s, ∑ k ∈ s, ∑ j ∈ s, ∑ l ∈ s, (if j = l then t i j * t k l else 0) = 0 := by
    have h1 : ∀ i k : ℕ, ∑ j ∈ s, ∑ l ∈ s, (if j = l then t i j * t k l else 0)
        = ∑ j ∈ s, t i j * t k j := by
      intro i k
      refine Finset.sum_congr rfl fun j hj => ?_
      simp [hj]
    simp only [h1]
    have h2' : ∑ i ∈ s, ∑ k ∈ s, ∑ j ∈ s, t i j * t k j
        = ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, t i j * t k j :=
      Finset.sum_congr rfl fun i hi => Finset.sum_comm
    rw [h2', Finset.sum_comm]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [← Finset.sum_mul_sum, hC j hj, zero_mul]
  have hD : ∑ i ∈ s, ∑ k ∈ s, ∑ j ∈ s, ∑ l ∈ s,
      (if i = k then (if j = l then t i j * t k l else 0) else 0) = 0 := by
    refine Eq.trans ?_ hQ
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun j hj => ?_
      simp [hj]
    · intro k hk hki
      simp [Ne.symm hki]
    · intro h
      exact absurd hi h
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hA, hB, hC', hD]
  simp

noncomputable def W (m : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))

noncomputable def J : ℂ := Complex.exp (2 * Real.pi * Complex.I / 4)

lemma ex (a k m : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (k : ℂ) / (m : ℂ)) = W m ^ (a * k) := by
  unfold W
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma ex4 (a k : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (k : ℂ) / 4) = J ^ (a * k) := by
  unfold J
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma W3 : W 3 ^ 2 + W 3 + 1 = 0 := by
  have h : ∑ i ∈ Finset.range 3, W 3 ^ i = 0 :=
    (Complex.isPrimitiveRoot_exp 3 (by norm_num)).geom_sum_eq_zero (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  linear_combination h

lemma W5 : W 5 ^ 4 + W 5 ^ 3 + W 5 ^ 2 + W 5 + 1 = 0 := by
  have h : ∑ i ∈ Finset.range 5, W 5 ^ i = 0 :=
    (Complex.isPrimitiveRoot_exp 5 (by norm_num)).geom_sum_eq_zero (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  linear_combination h

lemma J2 : J ^ 2 + 1 = 0 := by
  have h : J ^ 2 = Complex.exp (Real.pi * Complex.I) := by
    unfold J
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [h, Complex.exp_pi_mul_I]
  ring

set_option maxHeartbeats 4000000 in
theorem main : ∀ (c : Fin 7 → ℂ) (t : ℕ → ℕ → ℂ), (∀ i j : ℕ, t i j = ∑ s : Fin 7, c s * (if (![0, 0, 0, 0, 3, 3, 3] s : ℕ) ≤ i ∧ i < (![0, 0, 0, 0, 3, 3, 3] s : ℕ) + (![3, 3, 3, 3, 5, 5, 5] s : ℕ) ∧ (![0, 0, 4, 4, 0, 0, 0] s : ℕ) ≤ j ∧ j < (![0, 0, 4, 4, 0, 0, 0] s : ℕ) + 4 then Complex.exp (2 * Real.pi * Complex.I * ((![1, 2, 1, 2, 2, 3, 4] s : ℕ) : ℂ) * ((i - (![0, 0, 0, 0, 3, 3, 3] s : ℕ) : ℕ) : ℂ) / ((![3, 3, 3, 3, 5, 5, 5] s : ℕ) : ℂ)) * Complex.exp (2 * Real.pi * Complex.I * ((![1, 1, 2, 3, 3, 2, 1] s : ℕ) : ℂ) * ((j - (![0, 0, 4, 4, 0, 0, 0] s : ℕ) : ℕ) : ℂ) / 4) else 0)) → (∑ i ∈ Finset.range 8, ∑ k ∈ Finset.range 8, ∑ j ∈ Finset.range 8, ∑ l ∈ Finset.range 8, if i = k ∨ j = l then 0 else t i j * t k l) = 0 := by
  intro c t h
  simp only [ex, ex4] at h
  have hJ := J2
  have hw := W3
  have hz := W5
  have T_0_0 := h 0 0
  simp only [Fin.sum_univ_seven] at T_0_0
  simp at T_0_0
  have T_0_1 := h 0 1
  simp only [Fin.sum_univ_seven] at T_0_1
  simp at T_0_1
  have T_0_2 := h 0 2
  simp only [Fin.sum_univ_seven] at T_0_2
  simp at T_0_2
  have T_0_3 := h 0 3
  simp only [Fin.sum_univ_seven] at T_0_3
  simp at T_0_3
  have T_0_4 := h 0 4
  simp only [Fin.sum_univ_seven] at T_0_4
  simp at T_0_4
  have T_0_5 := h 0 5
  simp only [Fin.sum_univ_seven] at T_0_5
  simp at T_0_5
  have T_0_6 := h 0 6
  simp only [Fin.sum_univ_seven] at T_0_6
  simp at T_0_6
  have T_0_7 := h 0 7
  simp only [Fin.sum_univ_seven] at T_0_7
  simp at T_0_7
  have T_1_0 := h 1 0
  simp only [Fin.sum_univ_seven] at T_1_0
  simp at T_1_0
  have T_1_1 := h 1 1
  simp only [Fin.sum_univ_seven] at T_1_1
  simp at T_1_1
  have T_1_2 := h 1 2
  simp only [Fin.sum_univ_seven] at T_1_2
  simp at T_1_2
  have T_1_3 := h 1 3
  simp only [Fin.sum_univ_seven] at T_1_3
  simp at T_1_3
  have T_1_4 := h 1 4
  simp only [Fin.sum_univ_seven] at T_1_4
  simp at T_1_4
  have T_1_5 := h 1 5
  simp only [Fin.sum_univ_seven] at T_1_5
  simp at T_1_5
  have T_1_6 := h 1 6
  simp only [Fin.sum_univ_seven] at T_1_6
  simp at T_1_6
  have T_1_7 := h 1 7
  simp only [Fin.sum_univ_seven] at T_1_7
  simp at T_1_7
  have T_2_0 := h 2 0
  simp only [Fin.sum_univ_seven] at T_2_0
  simp at T_2_0
  have T_2_1 := h 2 1
  simp only [Fin.sum_univ_seven] at T_2_1
  simp at T_2_1
  have T_2_2 := h 2 2
  simp only [Fin.sum_univ_seven] at T_2_2
  simp at T_2_2
  have T_2_3 := h 2 3
  simp only [Fin.sum_univ_seven] at T_2_3
  simp at T_2_3
  have T_2_4 := h 2 4
  simp only [Fin.sum_univ_seven] at T_2_4
  simp at T_2_4
  have T_2_5 := h 2 5
  simp only [Fin.sum_univ_seven] at T_2_5
  simp at T_2_5
  have T_2_6 := h 2 6
  simp only [Fin.sum_univ_seven] at T_2_6
  simp at T_2_6
  have T_2_7 := h 2 7
  simp only [Fin.sum_univ_seven] at T_2_7
  simp at T_2_7
  have T_3_0 := h 3 0
  simp only [Fin.sum_univ_seven] at T_3_0
  simp at T_3_0
  have T_3_1 := h 3 1
  simp only [Fin.sum_univ_seven] at T_3_1
  simp at T_3_1
  have T_3_2 := h 3 2
  simp only [Fin.sum_univ_seven] at T_3_2
  simp at T_3_2
  have T_3_3 := h 3 3
  simp only [Fin.sum_univ_seven] at T_3_3
  simp at T_3_3
  have T_3_4 := h 3 4
  simp only [Fin.sum_univ_seven] at T_3_4
  simp at T_3_4
  have T_3_5 := h 3 5
  simp only [Fin.sum_univ_seven] at T_3_5
  simp at T_3_5
  have T_3_6 := h 3 6
  simp only [Fin.sum_univ_seven] at T_3_6
  simp at T_3_6
  have T_3_7 := h 3 7
  simp only [Fin.sum_univ_seven] at T_3_7
  simp at T_3_7
  have T_4_0 := h 4 0
  simp only [Fin.sum_univ_seven] at T_4_0
  simp at T_4_0
  have T_4_1 := h 4 1
  simp only [Fin.sum_univ_seven] at T_4_1
  simp at T_4_1
  have T_4_2 := h 4 2
  simp only [Fin.sum_univ_seven] at T_4_2
  simp at T_4_2
  have T_4_3 := h 4 3
  simp only [Fin.sum_univ_seven] at T_4_3
  simp at T_4_3
  have T_4_4 := h 4 4
  simp only [Fin.sum_univ_seven] at T_4_4
  simp at T_4_4
  have T_4_5 := h 4 5
  simp only [Fin.sum_univ_seven] at T_4_5
  simp at T_4_5
  have T_4_6 := h 4 6
  simp only [Fin.sum_univ_seven] at T_4_6
  simp at T_4_6
  have T_4_7 := h 4 7
  simp only [Fin.sum_univ_seven] at T_4_7
  simp at T_4_7
  have T_5_0 := h 5 0
  simp only [Fin.sum_univ_seven] at T_5_0
  simp at T_5_0
  have T_5_1 := h 5 1
  simp only [Fin.sum_univ_seven] at T_5_1
  simp at T_5_1
  have T_5_2 := h 5 2
  simp only [Fin.sum_univ_seven] at T_5_2
  simp at T_5_2
  have T_5_3 := h 5 3
  simp only [Fin.sum_univ_seven] at T_5_3
  simp at T_5_3
  have T_5_4 := h 5 4
  simp only [Fin.sum_univ_seven] at T_5_4
  simp at T_5_4
  have T_5_5 := h 5 5
  simp only [Fin.sum_univ_seven] at T_5_5
  simp at T_5_5
  have T_5_6 := h 5 6
  simp only [Fin.sum_univ_seven] at T_5_6
  simp at T_5_6
  have T_5_7 := h 5 7
  simp only [Fin.sum_univ_seven] at T_5_7
  simp at T_5_7
  have T_6_0 := h 6 0
  simp only [Fin.sum_univ_seven] at T_6_0
  simp at T_6_0
  have T_6_1 := h 6 1
  simp only [Fin.sum_univ_seven] at T_6_1
  simp at T_6_1
  have T_6_2 := h 6 2
  simp only [Fin.sum_univ_seven] at T_6_2
  simp at T_6_2
  have T_6_3 := h 6 3
  simp only [Fin.sum_univ_seven] at T_6_3
  simp at T_6_3
  have T_6_4 := h 6 4
  simp only [Fin.sum_univ_seven] at T_6_4
  simp at T_6_4
  have T_6_5 := h 6 5
  simp only [Fin.sum_univ_seven] at T_6_5
  simp at T_6_5
  have T_6_6 := h 6 6
  simp only [Fin.sum_univ_seven] at T_6_6
  simp at T_6_6
  have T_6_7 := h 6 7
  simp only [Fin.sum_univ_seven] at T_6_7
  simp at T_6_7
  have T_7_0 := h 7 0
  simp only [Fin.sum_univ_seven] at T_7_0
  simp at T_7_0
  have T_7_1 := h 7 1
  simp only [Fin.sum_univ_seven] at T_7_1
  simp at T_7_1
  have T_7_2 := h 7 2
  simp only [Fin.sum_univ_seven] at T_7_2
  simp at T_7_2
  have T_7_3 := h 7 3
  simp only [Fin.sum_univ_seven] at T_7_3
  simp at T_7_3
  have T_7_4 := h 7 4
  simp only [Fin.sum_univ_seven] at T_7_4
  simp at T_7_4
  have T_7_5 := h 7 5
  simp only [Fin.sum_univ_seven] at T_7_5
  simp at T_7_5
  have T_7_6 := h 7 6
  simp only [Fin.sum_univ_seven] at T_7_6
  simp at T_7_6
  have T_7_7 := h 7 7
  simp only [Fin.sum_univ_seven] at T_7_7
  simp at T_7_7
  refine dec (Finset.range 8) t ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_range] at hi
    interval_cases i
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, T_0_0, T_0_1, T_0_2, T_0_3, T_0_4, T_0_5, T_0_6, T_0_7]
      linear_combination ((1 : ℂ) * c 3 + (-1 : ℂ) * c 3 * J ^ 2 + (1 : ℂ) * c 3 * J ^ 3 + (1 : ℂ) * c 3 * J ^ 4 + (-1 : ℂ) * c 3 * J ^ 5 + (1 : ℂ) * c 3 * J ^ 7 + (1 : ℂ) * c 2 + (1 : ℂ) * c 2 * J ^ 4 + (1 : ℂ) * c 1 + (1 : ℂ) * c 1 * J + (1 : ℂ) * c 0 + (1 : ℂ) * c 0 * J) * hJ + ((0 : ℂ)) * hw + ((0 : ℂ)) * hz
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, T_1_0, T_1_1, T_1_2, T_1_3, T_1_4, T_1_5, T_1_6, T_1_7]
      linear_combination ((1 : ℂ) * c 3 * W 3 ^ 2 + (-1 : ℂ) * c 3 * W 3 ^ 2 * J ^ 2 + (1 : ℂ) * c 3 * W 3 ^ 2 * J ^ 3 + (1 : ℂ) * c 3 * W 3 ^ 2 * J ^ 4 + (-1 : ℂ) * c 3 * W 3 ^ 2 * J ^ 5 + (1 : ℂ) * c 3 * W 3 ^ 2 * J ^ 7 + (1 : ℂ) * c 2 * W 3 + (1 : ℂ) * c 2 * W 3 * J ^ 4 + (1 : ℂ) * c 1 * W 3 ^ 2 + (1 : ℂ) * c 1 * W 3 ^ 2 * J + (1 : ℂ) * c 0 * W 3 + (1 : ℂ) * c 0 * W 3 * J) * hJ + ((0 : ℂ)) * hw + ((0 : ℂ)) * hz
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, T_2_0, T_2_1, T_2_2, T_2_3, T_2_4, T_2_5, T_2_6, T_2_7]
      linear_combination ((1 : ℂ) * c 3 * W 3 ^ 4 + (-1 : ℂ) * c 3 * W 3 ^ 4 * J ^ 2 + (1 : ℂ) * c 3 * W 3 ^ 4 * J ^ 3 + (1 : ℂ) * c 3 * W 3 ^ 4 * J ^ 4 + (-1 : ℂ) * c 3 * W 3 ^ 4 * J ^ 5 + (1 : ℂ) * c 3 * W 3 ^ 4 * J ^ 7 + (1 : ℂ) * c 2 * W 3 ^ 2 + (1 : ℂ) * c 2 * W 3 ^ 2 * J ^ 4 + (1 : ℂ) * c 1 * W 3 ^ 4 + (1 : ℂ) * c 1 * W 3 ^ 4 * J + (1 : ℂ) * c 0 * W 3 ^ 2 + (1 : ℂ) * c 0 * W 3 ^ 2 * J) * hJ + ((0 : ℂ)) * hw + ((0 : ℂ)) * hz
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, T_3_0, T_3_1, T_3_2, T_3_3, T_3_4, T_3_5, T_3_6, T_3_7]
      linear_combination ((1 : ℂ) * c 6 + (1 : ℂ) * c 6 * J + (1 : ℂ) * c 5 + (1 : ℂ) * c 5 * J ^ 4 + (1 : ℂ) * c 4 + (-1 : ℂ) * c 4 * J ^ 2 + (1 : ℂ) * c 4 * J ^ 3 + (1 : ℂ) * c 4 * J ^ 4 + (-1 : ℂ) * c 4 * J ^ 5 + (1 : ℂ) * c 4 * J ^ 7) * hJ + ((0 : ℂ)) * hw + ((0 : ℂ)) * hz
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, T_4_0, T_4_1, T_4_2, T_4_3, T_4_4, T_4_5, T_4_6, T_4_7]
      linear_combination ((1 : ℂ) * c 6 * W 5 ^ 4 + (1 : ℂ) * c 6 * W 5 ^ 4 * J + (1 : ℂ) * c 5 * W 5 ^ 3 + (1 : ℂ) * c 5 * W 5 ^ 3 * J ^ 4 + (1 : ℂ) * c 4 * W 5 ^ 2 + (-1 : ℂ) * c 4 * W 5 ^ 2 * J ^ 2 + (1 : ℂ) * c 4 * W 5 ^ 2 * J ^ 3 + (1 : ℂ) * c 4 * W 5 ^ 2 * J ^ 4 + (-1 : ℂ) * c 4 * W 5 ^ 2 * J ^ 5 + (1 : ℂ) * c 4 * W 5 ^ 2 * J ^ 7) * hJ + ((0 : ℂ)) * hw + ((0 : ℂ)) * hz
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, T_5_0, T_5_1, T_5_2, T_5_3, T_5_4, T_5_5, T_5_6, T_5_7]
      linear_combination ((1 : ℂ) * c 6 * W 5 ^ 8 + (1 : ℂ) * c 6 * W 5 ^ 8 * J + (1 : ℂ) * c 5 * W 5 ^ 6 + (1 : ℂ) * c 5 * W 5 ^ 6 * J ^ 4 + (1 : ℂ) * c 4 * W 5 ^ 4 + (-1 : ℂ) * c 4 * W 5 ^ 4 * J ^ 2 + (1 : ℂ) * c 4 * W 5 ^ 4 * J ^ 3 + (1 : ℂ) * c 4 * W 5 ^ 4 * J ^ 4 + (-1 : ℂ) * c 4 * W 5 ^ 4 * J ^ 5 + (1 : ℂ) * c 4 * W 5 ^ 4 * J ^ 7) * hJ + ((0 : ℂ)) * hw + ((0 : ℂ)) * hz
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, T_6_0, T_6_1, T_6_2, T_6_3, T_6_4, T_6_5, T_6_6, T_6_7]
      linear_combination ((1 : ℂ) * c 6 * W 5 ^ 12 + (1 : ℂ) * c 6 * W 5 ^ 12 * J + (1 : ℂ) * c 5 * W 5 ^ 9 + (1 : ℂ) * c 5 * W 5 ^ 9 * J ^ 4 + (1 : ℂ) * c 4 * W 5 ^ 6 + (-1 : ℂ) * c 4 * W 5 ^ 6 * J ^ 2 + (1 : ℂ) * c 4 * W 5 ^ 6 * J ^ 3 + (1 : ℂ) * c 4 * W 5 ^ 6 * J ^ 4 + (-1 : ℂ) * c 4 * W 5 ^ 6 * J ^ 5 + (1 : ℂ) * c 4 * W 5 ^ 6 * J ^ 7) * hJ + ((0 : ℂ)) * hw + ((0 : ℂ)) * hz
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, T_7_0, T_7_1, T_7_2, T_7_3, T_7_4, T_7_5, T_7_6, T_7_7]
      linear_combination ((1 : ℂ) * c 6 * W 5 ^ 16 + (1 : ℂ) * c 6 * W 5 ^ 16 * J + (1 : ℂ) * c 5 * W 5 ^ 12 + (1 : ℂ) * c 5 * W 5 ^ 12 * J ^ 4 + (1 : ℂ) * c 4 * W 5 ^ 8 + (-1 : ℂ) * c 4 * W 5 ^ 8 * J ^ 2 + (1 : ℂ) * c 4 * W 5 ^ 8 * J ^ 3 + (1 : ℂ) * c 4 * W 5 ^ 8 * J ^ 4 + (-1 : ℂ) * c 4 * W 5 ^ 8 * J ^ 5 + (1 : ℂ) * c 4 * W 5 ^ 8 * J ^ 7) * hJ + ((0 : ℂ)) * hw + ((0 : ℂ)) * hz
  · intro j hj
    simp only [Finset.mem_range] at hj
    interval_cases j
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, T_0_0, T_1_0, T_2_0, T_3_0, T_4_0, T_5_0, T_6_0, T_7_0]
      linear_combination ((0 : ℂ)) * hJ + ((1 : ℂ) * c 1 + (-1 : ℂ) * c 1 * W 3 + (1 : ℂ) * c 1 * W 3 ^ 2 + (1 : ℂ) * c 0) * hw + ((1 : ℂ) * c 6 + (-1 : ℂ) * c 6 * W 5 + (1 : ℂ) * c 6 * W 5 ^ 4 + (-1 : ℂ) * c 6 * W 5 ^ 6 + (1 : ℂ) * c 6 * W 5 ^ 8 + (-1 : ℂ) * c 6 * W 5 ^ 11 + (1 : ℂ) * c 6 * W 5 ^ 12 + (1 : ℂ) * c 5 + (-1 : ℂ) * c 5 * W 5 + (1 : ℂ) * c 5 * W 5 ^ 3 + (-1 : ℂ) * c 5 * W 5 ^ 4 + (1 : ℂ) * c 5 * W 5 ^ 5 + (-1 : ℂ) * c 5 * W 5 ^ 7 + (1 : ℂ) * c 5 * W 5 ^ 8 + (1 : ℂ) * c 4 + (-1 : ℂ) * c 4 * W 5 + (1 : ℂ) * c 4 * W 5 ^ 2 + (-1 : ℂ) * c 4 * W 5 ^ 3 + (1 : ℂ) * c 4 * W 5 ^ 4) * hz
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, T_0_1, T_1_1, T_2_1, T_3_1, T_4_1, T_5_1, T_6_1, T_7_1]
      linear_combination ((1 : ℂ) * c 5 + (1 : ℂ) * c 5 * W 5 ^ 3 + (1 : ℂ) * c 5 * W 5 ^ 6 + (1 : ℂ) * c 5 * W 5 ^ 9 + (1 : ℂ) * c 5 * W 5 ^ 12 + (1 : ℂ) * c 4 * J + (1 : ℂ) * c 4 * W 5 ^ 2 * J + (1 : ℂ) * c 4 * W 5 ^ 4 * J + (1 : ℂ) * c 4 * W 5 ^ 6 * J + (1 : ℂ) * c 4 * W 5 ^ 8 * J) * hJ + ((1 : ℂ) * c 1 * J + (-1 : ℂ) * c 1 * W 3 * J + (1 : ℂ) * c 1 * W 3 ^ 2 * J + (1 : ℂ) * c 0 * J) * hw + ((1 : ℂ) * c 6 * J + (-1 : ℂ) * c 6 * W 5 * J + (1 : ℂ) * c 6 * W 5 ^ 4 * J + (-1 : ℂ) * c 6 * W 5 ^ 6 * J + (1 : ℂ) * c 6 * W 5 ^ 8 * J + (-1 : ℂ) * c 6 * W 5 ^ 11 * J + (1 : ℂ) * c 6 * W 5 ^ 12 * J + (-1 : ℂ) * c 5 + (1 : ℂ) * c 5 * W 5 + (-1 : ℂ) * c 5 * W 5 ^ 3 + (1 : ℂ) * c 5 * W 5 ^ 4 + (-1 : ℂ) * c 5 * W 5 ^ 5 + (1 : ℂ) * c 5 * W 5 ^ 7 + (-1 : ℂ) * c 5 * W 5 ^ 8 + (-1 : ℂ) * c 4 * J + (1 : ℂ) * c 4 * W 5 * J + (-1 : ℂ) * c 4 * W 5 ^ 2 * J + (1 : ℂ) * c 4 * W 5 ^ 3 * J + (-1 : ℂ) * c 4 * W 5 ^ 4 * J) * hz
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, T_0_2, T_1_2, T_2_2, T_3_2, T_4_2, T_5_2, T_6_2, T_7_2]
      linear_combination ((1 : ℂ) * c 6 + (1 : ℂ) * c 6 * W 5 ^ 4 + (1 : ℂ) * c 6 * W 5 ^ 8 + (1 : ℂ) * c 6 * W 5 ^ 12 + (1 : ℂ) * c 6 * W 5 ^ 16 + (-1 : ℂ) * c 5 + (1 : ℂ) * c 5 * J ^ 2 + (-1 : ℂ) * c 5 * W 5 ^ 3 + (1 : ℂ) * c 5 * W 5 ^ 3 * J ^ 2 + (-1 : ℂ) * c 5 * W 5 ^ 6 + (1 : ℂ) * c 5 * W 5 ^ 6 * J ^ 2 + (-1 : ℂ) * c 5 * W 5 ^ 9 + (1 : ℂ) * c 5 * W 5 ^ 9 * J ^ 2 + (-1 : ℂ) * c 5 * W 5 ^ 12 + (1 : ℂ) * c 5 * W 5 ^ 12 * J ^ 2 + (1 : ℂ) * c 4 + (-1 : ℂ) * c 4 * J ^ 2 + (1 : ℂ) * c 4 * J ^ 4 + (1 : ℂ) * c 4 * W 5 ^ 2 + (-1 : ℂ) * c 4 * W 5 ^ 2 * J ^ 2 + (1 : ℂ) * c 4 * W 5 ^ 2 * J ^ 4 + (1 : ℂ) * c 4 * W 5 ^ 4 + (-1 : ℂ) * c 4 * W 5 ^ 4 * J ^ 2 + (1 : ℂ) * c 4 * W 5 ^ 4 * J ^ 4 + (1 : ℂ) * c 4 * W 5 ^ 6 + (-1 : ℂ) * c 4 * W 5 ^ 6 * J ^ 2 + (1 : ℂ) * c 4 * W 5 ^ 6 * J ^ 4 + (1 : ℂ) * c 4 * W 5 ^ 8 + (-1 : ℂ) * c 4 * W 5 ^ 8 * J ^ 2 + (1 : ℂ) * c 4 * W 5 ^ 8 * J ^ 4 + (1 : ℂ) * c 1 + (1 : ℂ) * c 1 * W 3 ^ 2 + (1 : ℂ) * c 1 * W 3 ^ 4 + (1 : ℂ) * c 0 + (1 : ℂ) * c 0 * W 3 + (1 : ℂ) * c 0 * W 3 ^ 2) * hJ + ((-1 : ℂ) * c 1 + (1 : ℂ) * c 1 * W 3 + (-1 : ℂ) * c 1 * W 3 ^ 2 + (-1 : ℂ) * c 0) * hw + ((-1 : ℂ) * c 6 + (1 : ℂ) * c 6 * W 5 + (-1 : ℂ) * c 6 * W 5 ^ 4 + (1 : ℂ) * c 6 * W 5 ^ 6 + (-1 : ℂ) * c 6 * W 5 ^ 8 + (1 : ℂ) * c 6 * W 5 ^ 11 + (-1 : ℂ) * c 6 * W 5 ^ 12 + (1 : ℂ) * c 5 + (-1 : ℂ) * c 5 * W 5 + (1 : ℂ) * c 5 * W 5 ^ 3 + (-1 : ℂ) * c 5 * W 5 ^ 4 + (1 : ℂ) * c 5 * W 5 ^ 5 + (-1 : ℂ) * c 5 * W 5 ^ 7 + (1 : ℂ) * c 5 * W 5 ^ 8 + (-1 : ℂ) * c 4 + (1 : ℂ) * c 4 * W 5 + (-1 : ℂ) * c 4 * W 5 ^ 2 + (1 : ℂ) * c 4 * W 5 ^ 3 + (-1 : ℂ) * c 4 * W 5 ^ 4) * hz
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, T_0_3, T_1_3, T_2_3, T_3_3, T_4_3, T_5_3, T_6_3, T_7_3]
      linear_combination ((1 : ℂ) * c 6 * J + (1 : ℂ) * c 6 * W 5 ^ 4 * J + (1 : ℂ) * c 6 * W 5 ^ 8 * J + (1 : ℂ) * c 6 * W 5 ^ 12 * J + (1 : ℂ) * c 6 * W 5 ^ 16 * J + (1 : ℂ) * c 5 + (-1 : ℂ) * c 5 * J ^ 2 + (1 : ℂ) * c 5 * J ^ 4 + (1 : ℂ) * c 5 * W 5 ^ 3 + (-1 : ℂ) * c 5 * W 5 ^ 3 * J ^ 2 + (1 : ℂ) * c 5 * W 5 ^ 3 * J ^ 4 + (1 : ℂ) * c 5 * W 5 ^ 6 + (-1 : ℂ) * c 5 * W 5 ^ 6 * J ^ 2 + (1 : ℂ) * c 5 * W 5 ^ 6 * J ^ 4 + (1 : ℂ) * c 5 * W 5 ^ 9 + (-1 : ℂ) * c 5 * W 5 ^ 9 * J ^ 2 + (1 : ℂ) * c 5 * W 5 ^ 9 * J ^ 4 + (1 : ℂ) * c 5 * W 5 ^ 12 + (-1 : ℂ) * c 5 * W 5 ^ 12 * J ^ 2 + (1 : ℂ) * c 5 * W 5 ^ 12 * J ^ 4 + (-1 : ℂ) * c 4 * J + (1 : ℂ) * c 4 * J ^ 3 + (-1 : ℂ) * c 4 * J ^ 5 + (1 : ℂ) * c 4 * J ^ 7 + (-1 : ℂ) * c 4 * W 5 ^ 2 * J + (1 : ℂ) * c 4 * W 5 ^ 2 * J ^ 3 + (-1 : ℂ) * c 4 * W 5 ^ 2 * J ^ 5 + (1 : ℂ) * c 4 * W 5 ^ 2 * J ^ 7 + (-1 : ℂ) * c 4 * W 5 ^ 4 * J + (1 : ℂ) * c 4 * W 5 ^ 4 * J ^ 3 + (-1 : ℂ) * c 4 * W 5 ^ 4 * J ^ 5 + (1 : ℂ) * c 4 * W 5 ^ 4 * J ^ 7 + (-1 : ℂ) * c 4 * W 5 ^ 6 * J + (1 : ℂ) * c 4 * W 5 ^ 6 * J ^ 3 + (-1 : ℂ) * c 4 * W 5 ^ 6 * J ^ 5 + (1 : ℂ) * c 4 * W 5 ^ 6 * J ^ 7 + (-1 : ℂ) * c 4 * W 5 ^ 8 * J + (1 : ℂ) * c 4 * W 5 ^ 8 * J ^ 3 + (-1 : ℂ) * c 4 * W 5 ^ 8 * J ^ 5 + (1 : ℂ) * c 4 * W 5 ^ 8 * J ^ 7 + (1 : ℂ) * c 1 * J + (1 : ℂ) * c 1 * W 3 ^ 2 * J + (1 : ℂ) * c 1 * W 3 ^ 4 * J + (1 : ℂ) * c 0 * J + (1 : ℂ) * c 0 * W 3 * J + (1 : ℂ) * c 0 * W 3 ^ 2 * J) * hJ + ((-1 : ℂ) * c 1 * J + (1 : ℂ) * c 1 * W 3 * J + (-1 : ℂ) * c 1 * W 3 ^ 2 * J + (-1 : ℂ) * c 0 * J) * hw + ((-1 : ℂ) * c 6 * J + (1 : ℂ) * c 6 * W 5 * J + (-1 : ℂ) * c 6 * W 5 ^ 4 * J + (1 : ℂ) * c 6 * W 5 ^ 6 * J + (-1 : ℂ) * c 6 * W 5 ^ 8 * J + (1 : ℂ) * c 6 * W 5 ^ 11 * J + (-1 : ℂ) * c 6 * W 5 ^ 12 * J + (-1 : ℂ) * c 5 + (1 : ℂ) * c 5 * W 5 + (-1 : ℂ) * c 5 * W 5 ^ 3 + (1 : ℂ) * c 5 * W 5 ^ 4 + (-1 : ℂ) * c 5 * W 5 ^ 5 + (1 : ℂ) * c 5 * W 5 ^ 7 + (-1 : ℂ) * c 5 * W 5 ^ 8 + (1 : ℂ) * c 4 * J + (-1 : ℂ) * c 4 * W 5 * J + (1 : ℂ) * c 4 * W 5 ^ 2 * J + (-1 : ℂ) * c 4 * W 5 ^ 3 * J + (1 : ℂ) * c 4 * W 5 ^ 4 * J) * hz
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, T_0_4, T_1_4, T_2_4, T_3_4, T_4_4, T_5_4, T_6_4, T_7_4]
      linear_combination ((0 : ℂ)) * hJ + ((1 : ℂ) * c 3 + (-1 : ℂ) * c 3 * W 3 + (1 : ℂ) * c 3 * W 3 ^ 2 + (1 : ℂ) * c 2) * hw + ((0 : ℂ)) * hz
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, T_0_5, T_1_5, T_2_5, T_3_5, T_4_5, T_5_5, T_6_5, T_7_5]
      linear_combination ((1 : ℂ) * c 3 * J + (1 : ℂ) * c 3 * W 3 ^ 2 * J + (1 : ℂ) * c 3 * W 3 ^ 4 * J + (1 : ℂ) * c 2 + (1 : ℂ) * c 2 * W 3 + (1 : ℂ) * c 2 * W 3 ^ 2) * hJ + ((-1 : ℂ) * c 3 * J + (1 : ℂ) * c 3 * W 3 * J + (-1 : ℂ) * c 3 * W 3 ^ 2 * J + (-1 : ℂ) * c 2) * hw + ((0 : ℂ)) * hz
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, T_0_6, T_1_6, T_2_6, T_3_6, T_4_6, T_5_6, T_6_6, T_7_6]
      linear_combination ((1 : ℂ) * c 3 + (-1 : ℂ) * c 3 * J ^ 2 + (1 : ℂ) * c 3 * J ^ 4 + (1 : ℂ) * c 3 * W 3 ^ 2 + (-1 : ℂ) * c 3 * W 3 ^ 2 * J ^ 2 + (1 : ℂ) * c 3 * W 3 ^ 2 * J ^ 4 + (1 : ℂ) * c 3 * W 3 ^ 4 + (-1 : ℂ) * c 3 * W 3 ^ 4 * J ^ 2 + (1 : ℂ) * c 3 * W 3 ^ 4 * J ^ 4 + (-1 : ℂ) * c 2 + (1 : ℂ) * c 2 * J ^ 2 + (-1 : ℂ) * c 2 * W 3 + (1 : ℂ) * c 2 * W 3 * J ^ 2 + (-1 : ℂ) * c 2 * W 3 ^ 2 + (1 : ℂ) * c 2 * W 3 ^ 2 * J ^ 2) * hJ + ((-1 : ℂ) * c 3 + (1 : ℂ) * c 3 * W 3 + (-1 : ℂ) * c 3 * W 3 ^ 2 + (1 : ℂ) * c 2) * hw + ((0 : ℂ)) * hz
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, T_0_7, T_1_7, T_2_7, T_3_7, T_4_7, T_5_7, T_6_7, T_7_7]
      linear_combination ((-1 : ℂ) * c 3 * J + (1 : ℂ) * c 3 * J ^ 3 + (-1 : ℂ) * c 3 * J ^ 5 + (1 : ℂ) * c 3 * J ^ 7 + (-1 : ℂ) * c 3 * W 3 ^ 2 * J + (1 : ℂ) * c 3 * W 3 ^ 2 * J ^ 3 + (-1 : ℂ) * c 3 * W 3 ^ 2 * J ^ 5 + (1 : ℂ) * c 3 * W 3 ^ 2 * J ^ 7 + (-1 : ℂ) * c 3 * W 3 ^ 4 * J + (1 : ℂ) * c 3 * W 3 ^ 4 * J ^ 3 + (-1 : ℂ) * c 3 * W 3 ^ 4 * J ^ 5 + (1 : ℂ) * c 3 * W 3 ^ 4 * J ^ 7 + (1 : ℂ) * c 2 + (-1 : ℂ) * c 2 * J ^ 2 + (1 : ℂ) * c 2 * J ^ 4 + (1 : ℂ) * c 2 * W 3 + (-1 : ℂ) * c 2 * W 3 * J ^ 2 + (1 : ℂ) * c 2 * W 3 * J ^ 4 + (1 : ℂ) * c 2 * W 3 ^ 2 + (-1 : ℂ) * c 2 * W 3 ^ 2 * J ^ 2 + (1 : ℂ) * c 2 * W 3 ^ 2 * J ^ 4) * hJ + ((1 : ℂ) * c 3 * J + (-1 : ℂ) * c 3 * W 3 * J + (1 : ℂ) * c 3 * W 3 ^ 2 * J + (-1 : ℂ) * c 2) * hw + ((0 : ℂ)) * hz
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, T_0_0, T_0_1, T_0_2, T_0_3, T_0_4, T_0_5, T_0_6, T_0_7, T_1_0, T_1_1, T_1_2, T_1_3, T_1_4, T_1_5, T_1_6, T_1_7, T_2_0, T_2_1, T_2_2, T_2_3, T_2_4, T_2_5, T_2_6, T_2_7, T_3_0, T_3_1, T_3_2, T_3_3, T_3_4, T_3_5, T_3_6, T_3_7, T_4_0, T_4_1, T_4_2, T_4_3, T_4_4, T_4_5, T_4_6, T_4_7, T_5_0, T_5_1, T_5_2, T_5_3, T_5_4, T_5_5, T_5_6, T_5_7, T_6_0, T_6_1, T_6_2, T_6_3, T_6_4, T_6_5, T_6_6, T_6_7, T_7_0, T_7_1, T_7_2, T_7_3, T_7_4, T_7_5, T_7_6, T_7_7]
    linear_combination ((1 : ℂ) * c 6 ^ 2 + (1 : ℂ) * c 6 ^ 2 * J ^ 4 + (1 : ℂ) * c 6 ^ 2 * W 5 ^ 8 + (1 : ℂ) * c 6 ^ 2 * W 5 ^ 8 * J ^ 4 + (1 : ℂ) * c 6 ^ 2 * W 5 ^ 16 + (1 : ℂ) * c 6 ^ 2 * W 5 ^ 16 * J ^ 4 + (1 : ℂ) * c 6 ^ 2 * W 5 ^ 24 + (1 : ℂ) * c 6 ^ 2 * W 5 ^ 24 * J ^ 4 + (1 : ℂ) * c 6 ^ 2 * W 5 ^ 32 + (1 : ℂ) * c 6 ^ 2 * W 5 ^ 32 * J ^ 4 + (2 : ℂ) * c 5 * c 6 + (-2 : ℂ) * c 5 * c 6 * J ^ 2 + (2 : ℂ) * c 5 * c 6 * J ^ 3 + (2 : ℂ) * c 5 * c 6 * J ^ 4 + (-2 : ℂ) * c 5 * c 6 * J ^ 5 + (2 : ℂ) * c 5 * c 6 * J ^ 7 + (2 : ℂ) * c 5 * c 6 * W 5 ^ 7 + (-2 : ℂ) * c 5 * c 6 * W 5 ^ 7 * J ^ 2 + (2 : ℂ) * c 5 * c 6 * W 5 ^ 7 * J ^ 3 + (2 : ℂ) * c 5 * c 6 * W 5 ^ 7 * J ^ 4 + (-2 : ℂ) * c 5 * c 6 * W 5 ^ 7 * J ^ 5 + (2 : ℂ) * c 5 * c 6 * W 5 ^ 7 * J ^ 7 + (2 : ℂ) * c 5 * c 6 * W 5 ^ 14 + (-2 : ℂ) * c 5 * c 6 * W 5 ^ 14 * J ^ 2 + (2 : ℂ) * c 5 * c 6 * W 5 ^ 14 * J ^ 3 + (2 : ℂ) * c 5 * c 6 * W 5 ^ 14 * J ^ 4 + (-2 : ℂ) * c 5 * c 6 * W 5 ^ 14 * J ^ 5 + (2 : ℂ) * c 5 * c 6 * W 5 ^ 14 * J ^ 7 + (2 : ℂ) * c 5 * c 6 * W 5 ^ 21 + (-2 : ℂ) * c 5 * c 6 * W 5 ^ 21 * J ^ 2 + (2 : ℂ) * c 5 * c 6 * W 5 ^ 21 * J ^ 3 + (2 : ℂ) * c 5 * c 6 * W 5 ^ 21 * J ^ 4 + (-2 : ℂ) * c 5 * c 6 * W 5 ^ 21 * J ^ 5 + (2 : ℂ) * c 5 * c 6 * W 5 ^ 21 * J ^ 7 + (2 : ℂ) * c 5 * c 6 * W 5 ^ 28 + (-2 : ℂ) * c 5 * c 6 * W 5 ^ 28 * J ^ 2 + (2 : ℂ) * c 5 * c 6 * W 5 ^ 28 * J ^ 3 + (2 : ℂ) * c 5 * c 6 * W 5 ^ 28 * J ^ 4 + (-2 : ℂ) * c 5 * c 6 * W 5 ^ 28 * J ^ 5 + (2 : ℂ) * c 5 * c 6 * W 5 ^ 28 * J ^ 7 + (-3 : ℂ) * c 5 ^ 2 + (3 : ℂ) * c 5 ^ 2 * J ^ 2 + (-2 : ℂ) * c 5 ^ 2 * J ^ 4 + (2 : ℂ) * c 5 ^ 2 * J ^ 6 + (-1 : ℂ) * c 5 ^ 2 * J ^ 8 + (1 : ℂ) * c 5 ^ 2 * J ^ 10 + (-3 : ℂ) * c 5 ^ 2 * W 5 ^ 6 + (3 : ℂ) * c 5 ^ 2 * W 5 ^ 6 * J ^ 2 + (-2 : ℂ) * c 5 ^ 2 * W 5 ^ 6 * J ^ 4 + (2 : ℂ) * c 5 ^ 2 * W 5 ^ 6 * J ^ 6 + (-1 : ℂ) * c 5 ^ 2 * W 5 ^ 6 * J ^ 8 + (1 : ℂ) * c 5 ^ 2 * W 5 ^ 6 * J ^ 10 + (-3 : ℂ) * c 5 ^ 2 * W 5 ^ 12 + (3 : ℂ) * c 5 ^ 2 * W 5 ^ 12 * J ^ 2 + (-2 : ℂ) * c 5 ^ 2 * W 5 ^ 12 * J ^ 4 + (2 : ℂ) * c 5 ^ 2 * W 5 ^ 12 * J ^ 6 + (-1 : ℂ) * c 5 ^ 2 * W 5 ^ 12 * J ^ 8 + (1 : ℂ) * c 5 ^ 2 * W 5 ^ 12 * J ^ 10 + (-3 : ℂ) * c 5 ^ 2 * W 5 ^ 18 + (3 : ℂ) * c 5 ^ 2 * W 5 ^ 18 * J ^ 2 + (-2 : ℂ) * c 5 ^ 2 * W 5 ^ 18 * J ^ 4 + (2 : ℂ) * c 5 ^ 2 * W 5 ^ 18 * J ^ 6 + (-1 : ℂ) * c 5 ^ 2 * W 5 ^ 18 * J ^ 8 + (1 : ℂ) * c 5 ^ 2 * W 5 ^ 18 * J ^ 10 + (-3 : ℂ) * c 5 ^ 2 * W 5 ^ 24 + (3 : ℂ) * c 5 ^ 2 * W 5 ^ 24 * J ^ 2 + (-2 : ℂ) * c 5 ^ 2 * W 5 ^ 24 * J ^ 4 + (2 : ℂ) * c 5 ^ 2 * W 5 ^ 24 * J ^ 6 + (-1 : ℂ) * c 5 ^ 2 * W 5 ^ 24 * J ^ 8 + (1 : ℂ) * c 5 ^ 2 * W 5 ^ 24 * J ^ 10 + (-6 : ℂ) * c 4 * c 6 + (6 : ℂ) * c 4 * c 6 * J ^ 2 + (-4 : ℂ) * c 4 * c 6 * J ^ 4 + (4 : ℂ) * c 4 * c 6 * J ^ 6 + (-2 : ℂ) * c 4 * c 6 * J ^ 8 + (2 : ℂ) * c 4 * c 6 * J ^ 10 + (-6 : ℂ) * c 4 * c 6 * W 5 ^ 6 + (6 : ℂ) * c 4 * c 6 * W 5 ^ 6 * J ^ 2 + (-4 : ℂ) * c 4 * c 6 * W 5 ^ 6 * J ^ 4 + (4 : ℂ) * c 4 * c 6 * W 5 ^ 6 * J ^ 6 + (-2 : ℂ) * c 4 * c 6 * W 5 ^ 6 * J ^ 8 + (2 : ℂ) * c 4 * c 6 * W 5 ^ 6 * J ^ 10 + (-6 : ℂ) * c 4 * c 6 * W 5 ^ 12 + (6 : ℂ) * c 4 * c 6 * W 5 ^ 12 * J ^ 2 + (-4 : ℂ) * c 4 * c 6 * W 5 ^ 12 * J ^ 4 + (4 : ℂ) * c 4 * c 6 * W 5 ^ 12 * J ^ 6 + (-2 : ℂ) * c 4 * c 6 * W 5 ^ 12 * J ^ 8 + (2 : ℂ) * c 4 * c 6 * W 5 ^ 12 * J ^ 10 + (-6 : ℂ) * c 4 * c 6 * W 5 ^ 18 + (6 : ℂ) * c 4 * c 6 * W 5 ^ 18 * J ^ 2 + (-4 : ℂ) * c 4 * c 6 * W 5 ^ 18 * J ^ 4 + (4 : ℂ) * c 4 * c 6 * W 5 ^ 18 * J ^ 6 + (-2 : ℂ) * c 4 * c 6 * W 5 ^ 18 * J ^ 8 + (2 : ℂ) * c 4 * c 6 * W 5 ^ 18 * J ^ 10 + (-6 : ℂ) * c 4 * c 6 * W 5 ^ 24 + (6 : ℂ) * c 4 * c 6 * W 5 ^ 24 * J ^ 2 + (-4 : ℂ) * c 4 * c 6 * W 5 ^ 24 * J ^ 4 + (4 : ℂ) * c 4 * c 6 * W 5 ^ 24 * J ^ 6 + (-2 : ℂ) * c 4 * c 6 * W 5 ^ 24 * J ^ 8 + (2 : ℂ) * c 4 * c 6 * W 5 ^ 24 * J ^ 10 + (2 : ℂ) * c 4 * c 5 + (-2 : ℂ) * c 4 * c 5 * J ^ 2 + (2 : ℂ) * c 4 * c 5 * J ^ 4 + (2 : ℂ) * c 4 * c 5 * J ^ 5 + (-2 : ℂ) * c 4 * c 5 * J ^ 6 + (-2 : ℂ) * c 4 * c 5 * J ^ 7 + (2 : ℂ) * c 4 * c 5 * J ^ 8 + (2 : ℂ) * c 4 * c 5 * J ^ 9 + (-2 : ℂ) * c 4 * c 5 * J ^ 11 + (2 : ℂ) * c 4 * c 5 * J ^ 13 + (2 : ℂ) * c 4 * c 5 * W 5 ^ 5 + (-2 : ℂ) * c 4 * c 5 * W 5 ^ 5 * J ^ 2 + (2 : ℂ) * c 4 * c 5 * W 5 ^ 5 * J ^ 4 + (2 : ℂ) * c 4 * c 5 * W 5 ^ 5 * J ^ 5 + (-2 : ℂ) * c 4 * c 5 * W 5 ^ 5 * J ^ 6 + (-2 : ℂ) * c 4 * c 5 * W 5 ^ 5 * J ^ 7 + (2 : ℂ) * c 4 * c 5 * W 5 ^ 5 * J ^ 8 + (2 : ℂ) * c 4 * c 5 * W 5 ^ 5 * J ^ 9 + (-2 : ℂ) * c 4 * c 5 * W 5 ^ 5 * J ^ 11 + (2 : ℂ) * c 4 * c 5 * W 5 ^ 5 * J ^ 13 + (2 : ℂ) * c 4 * c 5 * W 5 ^ 10 + (-2 : ℂ) * c 4 * c 5 * W 5 ^ 10 * J ^ 2 + (2 : ℂ) * c 4 * c 5 * W 5 ^ 10 * J ^ 4 + (2 : ℂ) * c 4 * c 5 * W 5 ^ 10 * J ^ 5 + (-2 : ℂ) * c 4 * c 5 * W 5 ^ 10 * J ^ 6 + (-2 : ℂ) * c 4 * c 5 * W 5 ^ 10 * J ^ 7 + (2 : ℂ) * c 4 * c 5 * W 5 ^ 10 * J ^ 8 + (2 : ℂ) * c 4 * c 5 * W 5 ^ 10 * J ^ 9 + (-2 : ℂ) * c 4 * c 5 * W 5 ^ 10 * J ^ 11 + (2 : ℂ) * c 4 * c 5 * W 5 ^ 10 * J ^ 13 + (2 : ℂ) * c 4 * c 5 * W 5 ^ 15 + (-2 : ℂ) * c 4 * c 5 * W 5 ^ 15 * J ^ 2 + (2 : ℂ) * c 4 * c 5 * W 5 ^ 15 * J ^ 4 + (2 : ℂ) * c 4 * c 5 * W 5 ^ 15 * J ^ 5 + (-2 : ℂ) * c 4 * c 5 * W 5 ^ 15 * J ^ 6 + (-2 : ℂ) * c 4 * c 5 * W 5 ^ 15 * J ^ 7 + (2 : ℂ) * c 4 * c 5 * W 5 ^ 15 * J ^ 8 + (2 : ℂ) * c 4 * c 5 * W 5 ^ 15 * J ^ 9 + (-2 : ℂ) * c 4 * c 5 * W 5 ^ 15 * J ^ 11 + (2 : ℂ) * c 4 * c 5 * W 5 ^ 15 * J ^ 13 + (2 : ℂ) * c 4 * c 5 * W 5 ^ 20 + (-2 : ℂ) * c 4 * c 5 * W 5 ^ 20 * J ^ 2 + (2 : ℂ) * c 4 * c 5 * W 5 ^ 20 * J ^ 4 + (2 : ℂ) * c 4 * c 5 * W 5 ^ 20 * J ^ 5 + (-2 : ℂ) * c 4 * c 5 * W 5 ^ 20 * J ^ 6 + (-2 : ℂ) * c 4 * c 5 * W 5 ^ 20 * J ^ 7 + (2 : ℂ) * c 4 * c 5 * W 5 ^ 20 * J ^ 8 + (2 : ℂ) * c 4 * c 5 * W 5 ^ 20 * J ^ 9 + (-2 : ℂ) * c 4 * c 5 * W 5 ^ 20 * J ^ 11 + (2 : ℂ) * c 4 * c 5 * W 5 ^ 20 * J ^ 13 + (1 : ℂ) * c 4 ^ 2 + (-1 : ℂ) * c 4 ^ 2 * J ^ 2 + (1 : ℂ) * c 4 ^ 2 * J ^ 4 + (1 : ℂ) * c 4 ^ 2 * J ^ 12 + (-1 : ℂ) * c 4 ^ 2 * J ^ 14 + (1 : ℂ) * c 4 ^ 2 * J ^ 16 + (1 : ℂ) * c 4 ^ 2 * W 5 ^ 4 + (-1 : ℂ) * c 4 ^ 2 * W 5 ^ 4 * J ^ 2 + (1 : ℂ) * c 4 ^ 2 * W 5 ^ 4 * J ^ 4 + (1 : ℂ) * c 4 ^ 2 * W 5 ^ 4 * J ^ 12 + (-1 : ℂ) * c 4 ^ 2 * W 5 ^ 4 * J ^ 14 + (1 : ℂ) * c 4 ^ 2 * W 5 ^ 4 * J ^ 16 + (1 : ℂ) * c 4 ^ 2 * W 5 ^ 8 + (-1 : ℂ) * c 4 ^ 2 * W 5 ^ 8 * J ^ 2 + (1 : ℂ) * c 4 ^ 2 * W 5 ^ 8 * J ^ 4 + (1 : ℂ) * c 4 ^ 2 * W 5 ^ 8 * J ^ 12 + (-1 : ℂ) * c 4 ^ 2 * W 5 ^ 8 * J ^ 14 + (1 : ℂ) * c 4 ^ 2 * W 5 ^ 8 * J ^ 16 + (1 : ℂ) * c 4 ^ 2 * W 5 ^ 12 + (-1 : ℂ) * c 4 ^ 2 * W 5 ^ 12 * J ^ 2 + (1 : ℂ) * c 4 ^ 2 * W 5 ^ 12 * J ^ 4 + (1 : ℂ) * c 4 ^ 2 * W 5 ^ 12 * J ^ 12 + (-1 : ℂ) * c 4 ^ 2 * W 5 ^ 12 * J ^ 14 + (1 : ℂ) * c 4 ^ 2 * W 5 ^ 12 * J ^ 16 + (1 : ℂ) * c 4 ^ 2 * W 5 ^ 16 + (-1 : ℂ) * c 4 ^ 2 * W 5 ^ 16 * J ^ 2 + (1 : ℂ) * c 4 ^ 2 * W 5 ^ 16 * J ^ 4 + (1 : ℂ) * c 4 ^ 2 * W 5 ^ 16 * J ^ 12 + (-1 : ℂ) * c 4 ^ 2 * W 5 ^ 16 * J ^ 14 + (1 : ℂ) * c 4 ^ 2 * W 5 ^ 16 * J ^ 16 + (1 : ℂ) * c 3 ^ 2 + (-1 : ℂ) * c 3 ^ 2 * J ^ 2 + (1 : ℂ) * c 3 ^ 2 * J ^ 4 + (1 : ℂ) * c 3 ^ 2 * J ^ 12 + (-1 : ℂ) * c 3 ^ 2 * J ^ 14 + (1 : ℂ) * c 3 ^ 2 * J ^ 16 + (1 : ℂ) * c 3 ^ 2 * W 3 ^ 4 + (-1 : ℂ) * c 3 ^ 2 * W 3 ^ 4 * J ^ 2 + (1 : ℂ) * c 3 ^ 2 * W 3 ^ 4 * J ^ 4 + (1 : ℂ) * c 3 ^ 2 * W 3 ^ 4 * J ^ 12 + (-1 : ℂ) * c 3 ^ 2 * W 3 ^ 4 * J ^ 14 + (1 : ℂ) * c 3 ^ 2 * W 3 ^ 4 * J ^ 16 + (1 : ℂ) * c 3 ^ 2 * W 3 ^ 8 + (-1 : ℂ) * c 3 ^ 2 * W 3 ^ 8 * J ^ 2 + (1 : ℂ) * c 3 ^ 2 * W 3 ^ 8 * J ^ 4 + (1 : ℂ) * c 3 ^ 2 * W 3 ^ 8 * J ^ 12 + (-1 : ℂ) * c 3 ^ 2 * W 3 ^ 8 * J ^ 14 + (1 : ℂ) * c 3 ^ 2 * W 3 ^ 8 * J ^ 16 + (2 : ℂ) * c 2 * c 3 + (-2 : ℂ) * c 2 * c 3 * J ^ 2 + (2 : ℂ) * c 2 * c 3 * J ^ 4 + (2 : ℂ) * c 2 * c 3 * J ^ 5 + (-2 : ℂ) * c 2 * c 3 * J ^ 6 + (-2 : ℂ) * c 2 * c 3 * J ^ 7 + (2 : ℂ) * c 2 * c 3 * J ^ 8 + (2 : ℂ) * c 2 * c 3 * J ^ 9 + (-2 : ℂ) * c 2 * c 3 * J ^ 11 + (2 : ℂ) * c 2 * c 3 * J ^ 13 + (2 : ℂ) * c 2 * c 3 * W 3 ^ 3 + (-2 : ℂ) * c 2 * c 3 * W 3 ^ 3 * J ^ 2 + (2 : ℂ) * c 2 * c 3 * W 3 ^ 3 * J ^ 4 + (2 : ℂ) * c 2 * c 3 * W 3 ^ 3 * J ^ 5 + (-2 : ℂ) * c 2 * c 3 * W 3 ^ 3 * J ^ 6 + (-2 : ℂ) * c 2 * c 3 * W 3 ^ 3 * J ^ 7 + (2 : ℂ) * c 2 * c 3 * W 3 ^ 3 * J ^ 8 + (2 : ℂ) * c 2 * c 3 * W 3 ^ 3 * J ^ 9 + (-2 : ℂ) * c 2 * c 3 * W 3 ^ 3 * J ^ 11 + (2 : ℂ) * c 2 * c 3 * W 3 ^ 3 * J ^ 13 + (2 : ℂ) * c 2 * c 3 * W 3 ^ 6 + (-2 : ℂ) * c 2 * c 3 * W 3 ^ 6 * J ^ 2 + (2 : ℂ) * c 2 * c 3 * W 3 ^ 6 * J ^ 4 + (2 : ℂ) * c 2 * c 3 * W 3 ^ 6 * J ^ 5 + (-2 : ℂ) * c 2 * c 3 * W 3 ^ 6 * J ^ 6 + (-2 : ℂ) * c 2 * c 3 * W 3 ^ 6 * J ^ 7 + (2 : ℂ) * c 2 * c 3 * W 3 ^ 6 * J ^ 8 + (2 : ℂ) * c 2 * c 3 * W 3 ^ 6 * J ^ 9 + (-2 : ℂ) * c 2 * c 3 * W 3 ^ 6 * J ^ 11 + (2 : ℂ) * c 2 * c 3 * W 3 ^ 6 * J ^ 13 + (-3 : ℂ) * c 2 ^ 2 + (3 : ℂ) * c 2 ^ 2 * J ^ 2 + (-2 : ℂ) * c 2 ^ 2 * J ^ 4 + (2 : ℂ) * c 2 ^ 2 * J ^ 6 + (-1 : ℂ) * c 2 ^ 2 * J ^ 8 + (1 : ℂ) * c 2 ^ 2 * J ^ 10 + (-3 : ℂ) * c 2 ^ 2 * W 3 ^ 2 + (3 : ℂ) * c 2 ^ 2 * W 3 ^ 2 * J ^ 2 + (-2 : ℂ) * c 2 ^ 2 * W 3 ^ 2 * J ^ 4 + (2 : ℂ) * c 2 ^ 2 * W 3 ^ 2 * J ^ 6 + (-1 : ℂ) * c 2 ^ 2 * W 3 ^ 2 * J ^ 8 + (1 : ℂ) * c 2 ^ 2 * W 3 ^ 2 * J ^ 10 + (-3 : ℂ) * c 2 ^ 2 * W 3 ^ 4 + (3 : ℂ) * c 2 ^ 2 * W 3 ^ 4 * J ^ 2 + (-2 : ℂ) * c 2 ^ 2 * W 3 ^ 4 * J ^ 4 + (2 : ℂ) * c 2 ^ 2 * W 3 ^ 4 * J ^ 6 + (-1 : ℂ) * c 2 ^ 2 * W 3 ^ 4 * J ^ 8 + (1 : ℂ) * c 2 ^ 2 * W 3 ^ 4 * J ^ 10 + (1 : ℂ) * c 1 ^ 2 + (1 : ℂ) * c 1 ^ 2 * J ^ 4 + (1 : ℂ) * c 1 ^ 2 * W 3 ^ 4 + (1 : ℂ) * c 1 ^ 2 * W 3 ^ 4 * J ^ 4 + (1 : ℂ) * c 1 ^ 2 * W 3 ^ 8 + (1 : ℂ) * c 1 ^ 2 * W 3 ^ 8 * J ^ 4 + (2 : ℂ) * c 0 * c 1 + (2 : ℂ) * c 0 * c 1 * J ^ 4 + (2 : ℂ) * c 0 * c 1 * W 3 ^ 3 + (2 : ℂ) * c 0 * c 1 * W 3 ^ 3 * J ^ 4 + (2 : ℂ) * c 0 * c 1 * W 3 ^ 6 + (2 : ℂ) * c 0 * c 1 * W 3 ^ 6 * J ^ 4 + (1 : ℂ) * c 0 ^ 2 + (1 : ℂ) * c 0 ^ 2 * J ^ 4 + (1 : ℂ) * c 0 ^ 2 * W 3 ^ 2 + (1 : ℂ) * c 0 ^ 2 * W 3 ^ 2 * J ^ 4 + (1 : ℂ) * c 0 ^ 2 * W 3 ^ 4 + (1 : ℂ) * c 0 ^ 2 * W 3 ^ 4 * J ^ 4) * hJ + ((4 : ℂ) * c 2 ^ 2 + (-4 : ℂ) * c 2 ^ 2 * W 3 + (4 : ℂ) * c 2 ^ 2 * W 3 ^ 2) * hw + ((4 : ℂ) * c 5 ^ 2 + (-4 : ℂ) * c 5 ^ 2 * W 5 + (4 : ℂ) * c 5 ^ 2 * W 5 ^ 5 + (-4 : ℂ) * c 5 ^ 2 * W 5 ^ 7 + (4 : ℂ) * c 5 ^ 2 * W 5 ^ 10 + (-4 : ℂ) * c 5 ^ 2 * W 5 ^ 13 + (4 : ℂ) * c 5 ^ 2 * W 5 ^ 15 + (-4 : ℂ) * c 5 ^ 2 * W 5 ^ 19 + (4 : ℂ) * c 5 ^ 2 * W 5 ^ 20 + (8 : ℂ) * c 4 * c 6 + (-8 : ℂ) * c 4 * c 6 * W 5 + (8 : ℂ) * c 4 * c 6 * W 5 ^ 5 + (-8 : ℂ) * c 4 * c 6 * W 5 ^ 7 + (8 : ℂ) * c 4 * c 6 * W 5 ^ 10 + (-8 : ℂ) * c 4 * c 6 * W 5 ^ 13 + (8 : ℂ) * c 4 * c 6 * W 5 ^ 15 + (-8 : ℂ) * c 4 * c 6 * W 5 ^ 19 + (8 : ℂ) * c 4 * c 6 * W 5 ^ 20) * hz

end PEqualNP.Outside.L_gct_136

theorem PEqualNP.Outside.L_gct_136 : ∀ (c : Fin 7 → ℂ) (t : ℕ → ℕ → ℂ), (∀ i j : ℕ, t i j = ∑ s : Fin 7, c s * (if (![0, 0, 0, 0, 3, 3, 3] s : ℕ) ≤ i ∧ i < (![0, 0, 0, 0, 3, 3, 3] s : ℕ) + (![3, 3, 3, 3, 5, 5, 5] s : ℕ) ∧ (![0, 0, 4, 4, 0, 0, 0] s : ℕ) ≤ j ∧ j < (![0, 0, 4, 4, 0, 0, 0] s : ℕ) + 4 then Complex.exp (2 * Real.pi * Complex.I * ((![1, 2, 1, 2, 2, 3, 4] s : ℕ) : ℂ) * ((i - (![0, 0, 0, 0, 3, 3, 3] s : ℕ) : ℕ) : ℂ) / ((![3, 3, 3, 3, 5, 5, 5] s : ℕ) : ℂ)) * Complex.exp (2 * Real.pi * Complex.I * ((![1, 1, 2, 3, 3, 2, 1] s : ℕ) : ℂ) * ((j - (![0, 0, 4, 4, 0, 0, 0] s : ℕ) : ℕ) : ℂ) / 4) else 0)) → (∑ i ∈ Finset.range 8, ∑ k ∈ Finset.range 8, ∑ j ∈ Finset.range 8, ∑ l ∈ Finset.range 8, if i = k ∨ j = l then 0 else t i j * t k l) = 0 :=
  PEqualNP.Outside.L_gct_136.main

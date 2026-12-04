import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_314 :
  ∀ (r p : Nat), p ≤ r →
    let indices := Finset.range (r + 2)
    let weightedPower := fun j : Nat => ((r + 1).choose j : Int) * (j : Int) ^ p
    (indices.sum (fun j => (-1 : Int) ^ j * weightedPower j) = 0) ∧
    ((indices.filter (fun j => j % 2 = 0)).sum weightedPower =
      (indices.filter (fun j => j % 2 = 1)).sum weightedPower) := by
  intro r p hp
  dsimp only
  have hA : (Finset.range (r + 2)).sum (fun k => ((-1 : ℤ) ^ (r + 1 - k) * ((r + 1).choose k : ℤ)) * (k : ℤ) ^ p) = 0 := by
    have h0 := fwdDiff_iter_eq_sum_shift (h := (1 : ℤ)) (fun x : ℤ => x ^ p) (r + 1) 0
    rw [fwdDiff_iter_pow_eq_zero_of_lt (R := ℤ) (j := p) (n := r + 1) (by omega)] at h0
    simp only [Pi.zero_apply, zero_add, nsmul_eq_mul, mul_one, smul_eq_mul] at h0
    exact h0.symm
  have hS : (Finset.range (r + 2)).sum (fun j => (-1 : ℤ) ^ j * (((r + 1).choose j : ℤ) * (j : ℤ) ^ p)) = 0 := by
    have key : ∀ j ∈ Finset.range (r + 2), (-1 : ℤ) ^ j * (((r + 1).choose j : ℤ) * (j : ℤ) ^ p) =
        (-1 : ℤ) ^ (r + 1) * (((-1 : ℤ) ^ (r + 1 - j) * ((r + 1).choose j : ℤ)) * (j : ℤ) ^ p) := by
      intro j hj
      have hj' : j ≤ r + 1 := by
        rw [Finset.mem_range] at hj
        omega
      have e : (-1 : ℤ) ^ j = (-1 : ℤ) ^ (r + 1) * (-1 : ℤ) ^ (r + 1 - j) := by
        rw [← pow_add]
        have h2 : r + 1 + (r + 1 - j) = j + 2 * (r + 1 - j) := by omega
        rw [h2, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
      rw [e]
      ring
    rw [Finset.sum_congr rfl key, ← Finset.mul_sum, hA, mul_zero]
  refine ⟨hS, ?_⟩
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range (r + 2)) (fun j => j % 2 = 0)
    (fun j => (-1 : ℤ) ^ j * (((r + 1).choose j : ℤ) * (j : ℤ) ^ p))
  rw [hS] at hsplit
  have hodd : (Finset.range (r + 2)).filter (fun j => ¬ j % 2 = 0) =
      (Finset.range (r + 2)).filter (fun j => j % 2 = 1) := by
    ext j
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by omega⟩
  rw [hodd] at hsplit
  have he : ((Finset.range (r + 2)).filter (fun j => j % 2 = 0)).sum
      (fun j => (-1 : ℤ) ^ j * (((r + 1).choose j : ℤ) * (j : ℤ) ^ p)) =
      ((Finset.range (r + 2)).filter (fun j => j % 2 = 0)).sum (fun j => ((r + 1).choose j : ℤ) * (j : ℤ) ^ p) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_filter] at hj
    rw [Even.neg_one_pow (Nat.even_iff.mpr hj.2), one_mul]
  have ho : ((Finset.range (r + 2)).filter (fun j => j % 2 = 1)).sum
      (fun j => (-1 : ℤ) ^ j * (((r + 1).choose j : ℤ) * (j : ℤ) ^ p)) =
      -((Finset.range (r + 2)).filter (fun j => j % 2 = 1)).sum (fun j => ((r + 1).choose j : ℤ) * (j : ℤ) ^ p) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_filter] at hj
    rw [Odd.neg_one_pow (Nat.odd_iff.mpr hj.2)]
    ring
  rw [he, ho] at hsplit
  linarith

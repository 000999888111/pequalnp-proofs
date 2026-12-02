import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7390 : (¬ (∃ (n : ℕ) (cs : Fin n → ZMod 7 → Fin 3),
  0 < n ∧
  (∀ k : Fin n, ∀ i : ZMod 7, cs k i ≠ cs k (i + 1)) ∧
  (∀ i : ZMod 7,
    (Finset.univ : Finset (Fin n)).sum (fun k => if cs k (i - 1) = cs k (i + 1) then (1 : ℤ) else -1) = 0) ∧
  (∀ i j : ZMod 7, i ≠ j →
    (Finset.univ : Finset (Fin n)).sum (fun k =>
      (if cs k (i - 1) = cs k (i + 1) then (1 : ℤ) else -1) *
      (if cs k (j - 1) = cs k (j + 1) then (1 : ℤ) else -1)) = 0))) := by
  rintro ⟨n, cs, hn, hp, h1, h2⟩
  have key : ∀ c : ZMod 7 → Fin 3, (∀ i, c i ≠ c (i + 1)) →
      ∑ i : ZMod 7, (3 * (if c (i - 1) = c (i + 1) then (1 : ℤ) else -1)
        + 2 * ((if c (i - 1) = c (i + 1) then (1 : ℤ) else -1) * (if c (i + 2 - 1) = c (i + 2 + 1) then (1 : ℤ) else -1))
        + (if c (i - 1) = c (i + 1) then (1 : ℤ) else -1) * (if c (i + 3 - 1) = c (i + 3 + 1) then (1 : ℤ) else -1)) = -4 := by
    decide +kernel
  have h2' : ∀ i : ZMod 7, i ≠ i + 2 := by decide
  have h3' : ∀ i : ZMod 7, i ≠ i + 3 := by decide
  have hsum : ∑ k : Fin n, (-4 : ℤ) = 0 := by
    calc ∑ k : Fin n, (-4 : ℤ)
        = ∑ k : Fin n, ∑ i : ZMod 7, (3 * (if cs k (i - 1) = cs k (i + 1) then (1 : ℤ) else -1)
          + 2 * ((if cs k (i - 1) = cs k (i + 1) then (1 : ℤ) else -1) * (if cs k (i + 2 - 1) = cs k (i + 2 + 1) then (1 : ℤ) else -1))
          + (if cs k (i - 1) = cs k (i + 1) then (1 : ℤ) else -1) * (if cs k (i + 3 - 1) = cs k (i + 3 + 1) then (1 : ℤ) else -1)) :=
          Finset.sum_congr rfl (fun k _ => (key (cs k) (hp k)).symm)
      _ = ∑ i : ZMod 7, (3 * ∑ k : Fin n, (if cs k (i - 1) = cs k (i + 1) then (1 : ℤ) else -1)
          + 2 * ∑ k : Fin n, ((if cs k (i - 1) = cs k (i + 1) then (1 : ℤ) else -1) * (if cs k (i + 2 - 1) = cs k (i + 2 + 1) then (1 : ℤ) else -1))
          + ∑ k : Fin n, (if cs k (i - 1) = cs k (i + 1) then (1 : ℤ) else -1) * (if cs k (i + 3 - 1) = cs k (i + 3 + 1) then (1 : ℤ) else -1)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ = 0 := by
          refine Finset.sum_eq_zero (fun i _ => ?_)
          rw [h1 i, h2 i (i + 2) (h2' i), h2 i (i + 3) (h3' i)]
          norm_num
  simp at hsum
  omega

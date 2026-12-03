import Mathlib

theorem PEqualNP.Outside.L_lib_7546 :
    ∀ (m r k : ℕ) (c : Fin r → Fin m → ℤ) (s : Fin m → ℤ),
      (∀ i : Fin m, s i = 1 ∨ s i = -1) →
      (∀ j : Fin r,
        (Finset.univ.sum (fun i : Fin m => c j i * s i)) % 3 ≠ 0 ∨
        (Finset.univ.sum (fun i : Fin m => c j i)) % 2 ≠ 0) →
      ¬ ∃ H : Fin m → (Fin m → ℤ) → ℤ,
        ∀ x : Fin m → ℤ,
          (Finset.univ.prod (fun j : Fin r => Finset.univ.sum (fun i : Fin m => c j i * x i))) ^ k =
            Finset.univ.sum (fun i : Fin m => H i x * (x i ^ 2 - 1)) := by
  intro m r k c s hs hmod hex
  obtain ⟨H, hH⟩ := hex
  have hrow (j : Fin r) : Finset.univ.sum (fun i : Fin m => c j i * s i) ≠ 0 := by
    intro hzero
    rcases hmod j with hthree | htwo
    · exact hthree (by simp [hzero])
    · let d (i : Fin m) : ℤ := if s i = 1 then 0 else -(c j i)
      have hsum :
          Finset.univ.sum (fun i : Fin m => c j i * s i) =
            Finset.univ.sum (fun i : Fin m => c j i) + 2 * Finset.univ.sum d := by
        calc
          _ = Finset.univ.sum (fun i : Fin m => c j i + 2 * d i) := by
            apply Finset.sum_congr rfl
            intro i _
            rcases hs i with hi | hi <;> simp [d, hi] <;> ring
          _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]
      omega
  have hprod :
      (Finset.univ.prod (fun j : Fin r => Finset.univ.sum (fun i : Fin m => c j i * s i))) ^ k ≠ 0 :=
    pow_ne_zero k (Finset.prod_ne_zero_iff.mpr (fun j _ => hrow j))
  have hsquare (i : Fin m) : s i ^ 2 - 1 = 0 := by
    rcases hs i with hi | hi <;> norm_num [hi]
  exact hprod (by simpa only [hsquare, mul_zero, Finset.sum_const_zero] using hH s)

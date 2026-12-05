import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_22383 : (∀ (m s K d : ℕ) (grp : Fin s → Fin m) (valid : Fin m → Fin K → Prop)
  (P : Fin s → Fin K → Fin d → ℚ) (w : Fin s → Fin d → ℤ) (M : Fin m → ℚ),
  (∀ j : Fin d, (Finset.univ : Finset (Fin s)).sum (fun r => w r j) = 0) →
  (∀ (i : Fin m) (o : Fin K), valid i o →
    ((Finset.univ : Finset (Fin s)).filter (fun r => grp r = i)).sum (fun r =>
      (Finset.univ : Finset (Fin d)).sum (fun j => (w r j : ℚ) * P r o j)) ≤ M i) →
  (Finset.univ : Finset (Fin m)).sum M < 0 →
  ¬ ∃ (x : Fin m → Fin K → ℚ) (y : Fin d → ℚ),
    (∀ (i : Fin m) (o : Fin K), 0 ≤ x i o) ∧
    (∀ (i : Fin m) (o : Fin K), ¬valid i o → x i o = 0) ∧
    (∀ i : Fin m, (Finset.univ : Finset (Fin K)).sum (fun o => x i o) = 1) ∧
    (∀ (r : Fin s) (j : Fin d),
      (Finset.univ : Finset (Fin K)).sum (fun o => x (grp r) o * P r o j) = y j)) := by
  intro m s K d grp valid P w M hw hM hneg ⟨x, y, hx0, hxv, hx1, hxy⟩
  have h0 : ∑ r : Fin s, ∑ j : Fin d, (w r j : ℚ) * y j = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    rw [← Finset.sum_mul]
    have h2 : (∑ r : Fin s, (w r j : ℚ)) = 0 := by exact_mod_cast hw j
    rw [h2, zero_mul]
  have h1 : ∑ r : Fin s, ∑ j : Fin d, (w r j : ℚ) * y j
      = ∑ i : Fin m, ∑ o : Fin K, x i o *
          (∑ r ∈ Finset.univ.filter (fun r => grp r = i), ∑ j : Fin d, (w r j : ℚ) * P r o j) := by
    rw [← Finset.sum_fiberwise (s := Finset.univ) (g := grp)]
    apply Finset.sum_congr rfl
    intro i _
    have e : ∀ o : Fin K, x i o *
          (∑ r ∈ Finset.univ.filter (fun r => grp r = i), ∑ j : Fin d, (w r j : ℚ) * P r o j)
        = ∑ r ∈ Finset.univ.filter (fun r => grp r = i), ∑ j : Fin d,
            (w r j : ℚ) * (x i o * P r o j) := by
      intro o
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    simp only [e]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r hr
    have hri : grp r = i := (Finset.mem_filter.mp hr).2
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← hxy r j, hri, Finset.mul_sum]
  have h2 : ∑ i : Fin m, ∑ o : Fin K, x i o *
          (∑ r ∈ Finset.univ.filter (fun r => grp r = i), ∑ j : Fin d, (w r j : ℚ) * P r o j)
      ≤ ∑ i : Fin m, M i := by
    apply Finset.sum_le_sum
    intro i _
    calc ∑ o : Fin K, x i o *
          (∑ r ∈ Finset.univ.filter (fun r => grp r = i), ∑ j : Fin d, (w r j : ℚ) * P r o j)
        ≤ ∑ o : Fin K, x i o * M i := by
          apply Finset.sum_le_sum
          intro o _
          by_cases hv : valid i o
          · exact mul_le_mul_of_nonneg_left (hM i o hv) (hx0 i o)
          · rw [hxv i o hv]; simp
      _ = M i := by rw [← Finset.sum_mul, hx1 i, one_mul]
  rw [h1] at h0
  linarith

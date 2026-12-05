import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_18966 : ∀ (n m : ℕ) (adj : Fin n → Fin n → Prop)
  (I : Fin m → Finset (Fin n)) (w : Fin m → ℝ) (a : Fin n → ℝ) (B : ℝ),
  (∀ j : Fin m, ∀ u ∈ I j, ∀ v ∈ I j, ¬adj u v) →
  (∀ j : Fin m, 0 ≤ w j) →
  (Finset.univ : Finset (Fin m)).sum w = 3 →
  (∀ v : Fin n, ((Finset.univ : Finset (Fin m)).filter (fun j => v ∈ I j)).sum w = 1) →
  (∀ S : Finset (Fin n), (∀ u ∈ S, ∀ v ∈ S, ¬adj u v) → S.sum a ≤ B) →
  (Finset.univ : Finset (Fin n)).sum (fun v => a v * ((1 : ℝ) / 3)) ≤ B := by
  intro n m adj I w a B hI hw hsum hcov hB
  have key : (Finset.univ : Finset (Fin n)).sum a =
      (Finset.univ : Finset (Fin m)).sum (fun j => w j * (I j).sum a) := by
    calc (Finset.univ : Finset (Fin n)).sum a
        = (Finset.univ : Finset (Fin n)).sum (fun v =>
            a v * ((Finset.univ : Finset (Fin m)).filter (fun j => v ∈ I j)).sum w) := by
          apply Finset.sum_congr rfl
          intro v _
          rw [hcov v, mul_one]
      _ = (Finset.univ : Finset (Fin n)).sum (fun v =>
            (Finset.univ : Finset (Fin m)).sum (fun j => if v ∈ I j then w j * a v else 0)) := by
          apply Finset.sum_congr rfl
          intro v _
          rw [Finset.sum_filter, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          split_ifs <;> ring
      _ = (Finset.univ : Finset (Fin m)).sum (fun j =>
            (Finset.univ : Finset (Fin n)).sum (fun v => if v ∈ I j then w j * a v else 0)) :=
          Finset.sum_comm
      _ = (Finset.univ : Finset (Fin m)).sum (fun j => w j * (I j).sum a) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [← Finset.sum_filter, Finset.mul_sum]
          congr 1
          ext v
          simp
  have hle : (Finset.univ : Finset (Fin m)).sum (fun j => w j * (I j).sum a) ≤
      (Finset.univ : Finset (Fin m)).sum (fun j => w j * B) := by
    apply Finset.sum_le_sum
    intro j _
    exact mul_le_mul_of_nonneg_left (hB (I j) (hI j)) (hw j)
  have h3 : (Finset.univ : Finset (Fin m)).sum (fun j => w j * B) = 3 * B := by
    rw [← Finset.sum_mul, hsum]
  rw [← Finset.sum_mul]
  linarith

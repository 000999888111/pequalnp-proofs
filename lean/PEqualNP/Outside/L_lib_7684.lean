import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7684_aux

private def testVec {n : ℕ} (c : Fin n → ZMod 3) (k : ZMod 3) (u : Fin n) : ℤ :=
  if c u = k then 2 else -1

private theorem sq_sum (a : ZMod 3) :
    (if a = 0 then (2 : ℤ) else -1) * (if a = 0 then 2 else -1) +
    (if a = 1 then (2 : ℤ) else -1) * (if a = 1 then 2 else -1) +
    (if a = 2 then (2 : ℤ) else -1) * (if a = 2 then 2 else -1) = 6 := by
  fin_cases a <;> decide

private theorem prod_sum (a b : ZMod 3) (h : a ≠ b) :
    (if a = 0 then (2 : ℤ) else -1) * (if b = 0 then 2 else -1) +
    (if a = 1 then (2 : ℤ) else -1) * (if b = 1 then 2 else -1) +
    (if a = 2 then (2 : ℤ) else -1) * (if b = 2 then 2 else -1) = -3 := by
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl h | decide

end PEqualNP.Outside.L_lib_7684_aux

theorem PEqualNP.Outside.L_lib_7684 : (∀ (n d q : ℕ) (M : ℤ) (adj : Fin n → Fin n → Bool) (c : Fin n → ZMod 3),
  0 < n →
  (∀ u : Fin n, (Finset.univ.filter (fun v : Fin n => adj u v = true)).card = d) →
  (∀ u v : Fin n, adj u v = true → c u ≠ c v) →
  (∀ x : Fin n → ℤ,
    -M * (Finset.univ : Finset (Fin n)).sum (fun u => x u * x u) ≤
    (q : ℤ) * (Finset.univ : Finset (Fin n)).sum (fun u =>
      (Finset.univ : Finset (Fin n)).sum (fun v =>
        if adj u v = true then x u * x v else (0 : ℤ)))) →
  (q : ℤ) * (d : ℤ) ≤ 2 * M) := by
  intro n d q M adj c hn hdeg hcol hquad
  have h0 := hquad (PEqualNP.Outside.L_lib_7684_aux.testVec c 0)
  have h1 := hquad (PEqualNP.Outside.L_lib_7684_aux.testVec c 1)
  have h2 := hquad (PEqualNP.Outside.L_lib_7684_aux.testVec c 2)
  have hsum :
      -M * ((Finset.univ : Finset (Fin n)).sum (fun u =>
          PEqualNP.Outside.L_lib_7684_aux.testVec c 0 u * PEqualNP.Outside.L_lib_7684_aux.testVec c 0 u) +
        (Finset.univ : Finset (Fin n)).sum (fun u =>
          PEqualNP.Outside.L_lib_7684_aux.testVec c 1 u * PEqualNP.Outside.L_lib_7684_aux.testVec c 1 u) +
        (Finset.univ : Finset (Fin n)).sum (fun u =>
          PEqualNP.Outside.L_lib_7684_aux.testVec c 2 u * PEqualNP.Outside.L_lib_7684_aux.testVec c 2 u)) ≤
      (q : ℤ) * ((Finset.univ : Finset (Fin n)).sum (fun u =>
          (Finset.univ : Finset (Fin n)).sum (fun v =>
            if adj u v = true then
              PEqualNP.Outside.L_lib_7684_aux.testVec c 0 u * PEqualNP.Outside.L_lib_7684_aux.testVec c 0 v
            else (0 : ℤ))) +
        (Finset.univ : Finset (Fin n)).sum (fun u =>
          (Finset.univ : Finset (Fin n)).sum (fun v =>
            if adj u v = true then
              PEqualNP.Outside.L_lib_7684_aux.testVec c 1 u * PEqualNP.Outside.L_lib_7684_aux.testVec c 1 v
            else (0 : ℤ))) +
        (Finset.univ : Finset (Fin n)).sum (fun u =>
          (Finset.univ : Finset (Fin n)).sum (fun v =>
            if adj u v = true then
              PEqualNP.Outside.L_lib_7684_aux.testVec c 2 u * PEqualNP.Outside.L_lib_7684_aux.testVec c 2 v
            else (0 : ℤ)))) := by
    linarith
  have hlhs :
      (Finset.univ : Finset (Fin n)).sum (fun u =>
          PEqualNP.Outside.L_lib_7684_aux.testVec c 0 u * PEqualNP.Outside.L_lib_7684_aux.testVec c 0 u) +
        (Finset.univ : Finset (Fin n)).sum (fun u =>
          PEqualNP.Outside.L_lib_7684_aux.testVec c 1 u * PEqualNP.Outside.L_lib_7684_aux.testVec c 1 u) +
        (Finset.univ : Finset (Fin n)).sum (fun u =>
          PEqualNP.Outside.L_lib_7684_aux.testVec c 2 u * PEqualNP.Outside.L_lib_7684_aux.testVec c 2 u) =
      6 * (n : ℤ) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hpt : ∀ u : Fin n,
        PEqualNP.Outside.L_lib_7684_aux.testVec c 0 u * PEqualNP.Outside.L_lib_7684_aux.testVec c 0 u +
        PEqualNP.Outside.L_lib_7684_aux.testVec c 1 u * PEqualNP.Outside.L_lib_7684_aux.testVec c 1 u +
        PEqualNP.Outside.L_lib_7684_aux.testVec c 2 u * PEqualNP.Outside.L_lib_7684_aux.testVec c 2 u = 6 := by
      intro u
      exact PEqualNP.Outside.L_lib_7684_aux.sq_sum (c u)
    simp only [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hrhs :
      (Finset.univ : Finset (Fin n)).sum (fun u =>
          (Finset.univ : Finset (Fin n)).sum (fun v =>
            if adj u v = true then
              PEqualNP.Outside.L_lib_7684_aux.testVec c 0 u * PEqualNP.Outside.L_lib_7684_aux.testVec c 0 v
            else (0 : ℤ))) +
        (Finset.univ : Finset (Fin n)).sum (fun u =>
          (Finset.univ : Finset (Fin n)).sum (fun v =>
            if adj u v = true then
              PEqualNP.Outside.L_lib_7684_aux.testVec c 1 u * PEqualNP.Outside.L_lib_7684_aux.testVec c 1 v
            else (0 : ℤ))) +
        (Finset.univ : Finset (Fin n)).sum (fun u =>
          (Finset.univ : Finset (Fin n)).sum (fun v =>
            if adj u v = true then
              PEqualNP.Outside.L_lib_7684_aux.testVec c 2 u * PEqualNP.Outside.L_lib_7684_aux.testVec c 2 v
            else (0 : ℤ))) =
      -3 * (n : ℤ) * (d : ℤ) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hrow : ∀ u : Fin n,
        (Finset.univ : Finset (Fin n)).sum (fun v =>
          if adj u v = true then
            PEqualNP.Outside.L_lib_7684_aux.testVec c 0 u * PEqualNP.Outside.L_lib_7684_aux.testVec c 0 v
          else (0 : ℤ)) +
        (Finset.univ : Finset (Fin n)).sum (fun v =>
          if adj u v = true then
            PEqualNP.Outside.L_lib_7684_aux.testVec c 1 u * PEqualNP.Outside.L_lib_7684_aux.testVec c 1 v
          else (0 : ℤ)) +
        (Finset.univ : Finset (Fin n)).sum (fun v =>
          if adj u v = true then
            PEqualNP.Outside.L_lib_7684_aux.testVec c 2 u * PEqualNP.Outside.L_lib_7684_aux.testVec c 2 v
          else (0 : ℤ)) = -3 * (d : ℤ) := by
      intro u
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      have hcell : ∀ v : Fin n,
          (if adj u v = true then
            PEqualNP.Outside.L_lib_7684_aux.testVec c 0 u * PEqualNP.Outside.L_lib_7684_aux.testVec c 0 v
          else (0 : ℤ)) +
          (if adj u v = true then
            PEqualNP.Outside.L_lib_7684_aux.testVec c 1 u * PEqualNP.Outside.L_lib_7684_aux.testVec c 1 v
          else (0 : ℤ)) +
          (if adj u v = true then
            PEqualNP.Outside.L_lib_7684_aux.testVec c 2 u * PEqualNP.Outside.L_lib_7684_aux.testVec c 2 v
          else (0 : ℤ)) =
          if adj u v = true then (-3 : ℤ) else 0 := by
        intro v
        by_cases h : adj u v = true
        · simp only [h, ↓reduceIte]
          exact PEqualNP.Outside.L_lib_7684_aux.prod_sum (c u) (c v) (hcol u v h)
        · simp [h]
      simp only [hcell, ← Finset.sum_filter, Finset.sum_const, hdeg u, nsmul_eq_mul]
      ring
    simp only [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hlhs, hrhs] at hsum
  have hnZ : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn
  nlinarith

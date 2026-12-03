import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7659 :
    ∀ (n d q : ℕ) (L : ℤ) (adj : Fin n → Fin n → Bool),
      (∀ u v : Fin n, adj u v = adj v u) →
      (∀ u : Fin n, (Finset.univ.filter (fun v : Fin n => adj u v = true)).card = d) →
      (∀ x : Fin n → ℤ, (Finset.univ : Finset (Fin n)).sum x = 0 →
        (q : ℤ) * (Finset.univ : Finset (Fin n)).sum (fun u =>
          (Finset.univ : Finset (Fin n)).sum (fun v =>
            if adj u v = true then x u * x v else (0 : ℤ))) ≤
        L * (Finset.univ : Finset (Fin n)).sum (fun u => x u * x u)) →
      ∀ U : Finset (Fin n),
        let K : ℕ := U.card;
        let dE : ℕ := (Finset.univ.filter (fun p : Fin n × Fin n =>
          p.1 ∈ U ∧ p.2 ∈ U ∧ adj p.1 p.2 = true)).card;
        (n : ℤ) * (q : ℤ) * (dE : ℤ) ≤
          ((q : ℤ) * (d : ℤ) - L) * ((K : ℤ) * (K : ℤ)) + L * (n : ℤ) * (K : ℤ) := by
  intro n d q L adj hsym hdeg hspec U K dE
  by_cases hn0 : n = 0
  · subst hn0
    have hK0 : K = 0 := by
      dsimp only [K]
      exact Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty U)
    rw [hK0]
    simp
  · have hn_pos : (0 : ℤ) < (n : ℤ) := by omega
    let x : Fin n → ℤ := fun u => (if u ∈ U then (n : ℤ) else 0) - (K : ℤ)
    have hsum_ind : (Finset.univ : Finset (Fin n)).sum (fun u => if u ∈ U then (n : ℤ) else 0) = (K : ℤ) * (n : ℤ) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hf : Finset.univ.filter (fun u : Fin n => u ∈ U) = U := by ext u; simp
      rw [hf]
    have hx_sum : (Finset.univ : Finset (Fin n)).sum x = 0 := by
      dsimp only [x]
      rw [Finset.sum_sub_distrib, hsum_ind, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hx_sq : (Finset.univ : Finset (Fin n)).sum (fun u => x u * x u) = (n : ℤ) * (K : ℤ) * ((n : ℤ) - (K : ℤ)) := by
      have hterm : ∀ u : Fin n, x u * x u =
          (if u ∈ U then (n : ℤ) * (n : ℤ) - 2 * (n : ℤ) * (K : ℤ) else 0) + (K : ℤ) * (K : ℤ) := by
        intro u; dsimp only [x]; split_ifs <;> ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
      have hf : Finset.univ.filter (fun u : Fin n => u ∈ U) = U := by ext u; simp
      rw [hf]
      dsimp only [K]
      ring
    have hrow : ∀ u : Fin n,
        (Finset.univ : Finset (Fin n)).sum (fun v => if adj u v = true then (1 : ℤ) else 0) = (d : ℤ) := by
      intro u
      rw [Finset.sum_boole]
      exact congrArg Nat.cast (hdeg u)
    have hcol : ∀ v : Fin n,
        (Finset.univ : Finset (Fin n)).sum (fun u => if adj u v = true then (1 : ℤ) else 0) = (d : ℤ) := by
      intro v
      have heq : (Finset.univ : Finset (Fin n)).sum (fun u => if adj u v = true then (1 : ℤ) else 0) =
          (Finset.univ : Finset (Fin n)).sum (fun u => if adj v u = true then (1 : ℤ) else 0) :=
        Finset.sum_congr rfl fun u _ => by rw [hsym u v]
      rw [heq, hrow v]
    have hdE_sum : (Finset.univ : Finset (Fin n)).sum (fun u =>
        (Finset.univ : Finset (Fin n)).sum (fun v =>
          if adj u v = true then (if u ∈ U then (n : ℤ) else 0) * (if v ∈ U then (n : ℤ) else 0) else 0)) =
        (n : ℤ) * (n : ℤ) * (dE : ℤ) := by
      have h1 : (Finset.univ : Finset (Fin n)).sum (fun u =>
          (Finset.univ : Finset (Fin n)).sum (fun v =>
            if adj u v = true then (if u ∈ U then (n : ℤ) else 0) * (if v ∈ U then (n : ℤ) else 0) else 0)) =
          (Finset.univ : Finset (Fin n × Fin n)).sum (fun p =>
            if p.1 ∈ U ∧ p.2 ∈ U ∧ adj p.1 p.2 = true then (n : ℤ) * (n : ℤ) else 0) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        by_cases hu : u ∈ U <;> by_cases hv : v ∈ U <;> by_cases ha : adj u v = true <;> simp [hu, hv, ha]
      rw [h1, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      dsimp only [dE]
      ring
    have hquad : (Finset.univ : Finset (Fin n)).sum (fun u =>
        (Finset.univ : Finset (Fin n)).sum (fun v =>
          if adj u v = true then x u * x v else (0 : ℤ))) =
        (n : ℤ) * (n : ℤ) * (dE : ℤ) - (n : ℤ) * (K : ℤ) * (K : ℤ) * (d : ℤ) := by
      have hexp : ∀ u v : Fin n,
          (if adj u v = true then x u * x v else (0 : ℤ)) =
          (if adj u v = true then (if u ∈ U then (n : ℤ) else 0) * (if v ∈ U then (n : ℤ) else 0) else 0) -
          (K : ℤ) * ((if u ∈ U then (n : ℤ) else 0) * (if adj u v = true then (1 : ℤ) else 0)) -
          (K : ℤ) * ((if v ∈ U then (n : ℤ) else 0) * (if adj u v = true then (1 : ℤ) else 0)) +
          (K : ℤ) * (K : ℤ) * (if adj u v = true then (1 : ℤ) else 0) := by
        intro u v; dsimp only [x]; split_ifs <;> ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hdE_sum]
      have hT2 : (Finset.univ : Finset (Fin n)).sum (fun u =>
          (if u ∈ U then (n : ℤ) else 0) *
          (Finset.univ : Finset (Fin n)).sum (fun v => if adj u v = true then (1 : ℤ) else 0)) =
          (K : ℤ) * (n : ℤ) * (d : ℤ) := by
        simp_rw [hrow, ← Finset.sum_mul, hsum_ind]
      have hT3 : (Finset.univ : Finset (Fin n)).sum (fun u =>
          (Finset.univ : Finset (Fin n)).sum (fun v =>
            (if v ∈ U then (n : ℤ) else 0) * (if adj u v = true then (1 : ℤ) else 0))) =
          (K : ℤ) * (n : ℤ) * (d : ℤ) := by
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, hcol, ← Finset.sum_mul, hsum_ind]
      have hT4 : (Finset.univ : Finset (Fin n)).sum (fun u =>
          (Finset.univ : Finset (Fin n)).sum (fun v =>
            if adj u v = true then (1 : ℤ) else 0)) = (n : ℤ) * (d : ℤ) := by
        simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hT2, hT3, hT4]
      ring
    have hsp := hspec x hx_sum
    rw [hquad, hx_sq] at hsp
    nlinarith

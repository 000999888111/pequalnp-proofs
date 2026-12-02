import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7505_aux

private lemma entry_prod {K : Type} [Field K] (r : ℕ) (α β : Fin r → Fin 3) :
    (if ∀ i : Fin r, α i ≠ β i then (1 : K) else 0) =
      ∏ i : Fin r, (if α i ≠ β i then (1 : K) else 0) := by
  by_cases h : ∀ i : Fin r, α i ≠ β i
  · simp [h]
  · simp only [h, ↓reduceIte]
    push Not at h
    obtain ⟨i, hi⟩ := h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm

private lemma factor_eval {K : Type} [Field K] (a c : Fin 3) :
    (∑ b : Fin 3, (if a ≠ b then (1 : K) else 0) * (if b = c then (-1 : K) else 1)) =
      if a = c then (2 : K) else 0 := by
  fin_cases a <;> fin_cases c <;> simp [Fin.sum_univ_three] <;> ring

private lemma prod_diag {K : Type} [Field K] (r : ℕ) (α γ : Fin r → Fin 3) :
    (∏ i : Fin r, (if α i = γ i then (2 : K) else 0)) =
      if α = γ then (2 : K) ^ r else 0 := by
  by_cases h : α = γ
  · subst h
    simp
  · simp only [h, ↓reduceIte]
    have hne : ∃ i : Fin r, α i ≠ γ i := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    obtain ⟨i, hi⟩ := hne
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem solve : ∀ {K : Type} [Field K], (2 : K) ≠ 0 → ∀ (r : ℕ),
    (Matrix.of fun (α β : Fin r → Fin 3) =>
      if ∀ i : Fin r, α i ≠ β i then (1 : K) else 0).rank = 3 ^ r := by
  intro K _ h2 r
  let M : Matrix (Fin r → Fin 3) (Fin r → Fin 3) K :=
    Matrix.of fun α β => if ∀ i : Fin r, α i ≠ β i then (1 : K) else 0
  let N : Matrix (Fin r → Fin 3) (Fin r → Fin 3) K :=
    Matrix.of fun α β => ((2 : K)⁻¹) ^ r * ∏ i : Fin r, (if α i = β i then (-1 : K) else 1)
  have hMN : M * N = 1 := by
    ext α γ
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, M, N]
    have hpull : (∑ β : Fin r → Fin 3,
        (if ∀ i : Fin r, α i ≠ β i then (1 : K) else 0) *
          (((2 : K)⁻¹) ^ r * ∏ i : Fin r, (if β i = γ i then (-1 : K) else 1))) =
        ((2 : K)⁻¹) ^ r * ∑ β : Fin r → Fin 3,
          ∏ i : Fin r, ((if α i ≠ β i then (1 : K) else 0) * (if β i = γ i then (-1 : K) else 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [entry_prod r α β, Finset.prod_mul_distrib]
      ring
    have hps := Fintype.prod_sum (fun (i : Fin r) (b : Fin 3) => (if α i ≠ b then (1 : K) else 0) * (if b = γ i then (-1 : K) else 1))
    rw [hpull, ← hps]
    have hfac : (∏ i : Fin r, ∑ b : Fin 3,
        (if α i ≠ b then (1 : K) else 0) * (if b = γ i then (-1 : K) else 1)) =
        ∏ i : Fin r, (if α i = γ i then (2 : K) else 0) :=
      Finset.prod_congr rfl fun i _ => factor_eval (α i) (γ i)
    rw [hfac, prod_diag]
    by_cases h : α = γ
    · subst h
      simp only [↓reduceIte, ← mul_pow, inv_mul_cancel₀ h2, one_pow]
    · simp [h]
  have hsurj : Function.Surjective M.mulVecLin := by
    intro v
    refine ⟨N.mulVecLin v, ?_⟩
    rw [← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, hMN, Matrix.mulVecLin_one, LinearMap.id_apply]
  have hrange : LinearMap.range M.mulVecLin = ⊤ := LinearMap.range_eq_top.mpr hsurj
  change Module.finrank K (LinearMap.range M.mulVecLin) = 3 ^ r
  rw [hrange, finrank_top, Module.finrank_pi, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

end PEqualNP.Outside.L_lib_7505_aux

theorem PEqualNP.Outside.L_lib_7505 : ∀ {K : Type} [Field K], (2 : K) ≠ 0 → ∀ (r : ℕ),
  (Matrix.of fun (α β : Fin r → Fin 3) =>
    if ∀ i : Fin r, α i ≠ β i then (1 : K) else 0).rank = 3 ^ r :=
  PEqualNP.Outside.L_lib_7505_aux.solve

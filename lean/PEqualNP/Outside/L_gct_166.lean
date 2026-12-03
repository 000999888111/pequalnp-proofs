import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_gct_166 : (∀ (d q : ℕ) (g : Fin q → MvPolynomial (Fin d) ℂ), 1 ≤ q → (∀ j, MvPolynomial.constantCoeff (g j) = 1) → ∑ j, g j = MvPolynomial.C (q : ℂ) → ∃ s : Finset (MvPolynomial (Fin d) ℂ), Ideal.span (s : Set (MvPolynomial (Fin d) ℂ)) = Ideal.span (Set.range fun j => g j - 1) ∧ s.card + 1 ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range g))) := by
  intro d q g hq hc hsum
  classical
  set t : Set (MvPolynomial (Fin d) ℂ) := Set.range fun j => g j - 1 with ht
  obtain ⟨b, hbt, hspan, hli⟩ := exists_linearIndependent ℂ t
  have hbfin : b.Finite := (Set.finite_range _).subset hbt
  haveI : Fintype b := hbfin.fintype

  have key : ∀ S : Set (MvPolynomial (Fin d) ℂ), ∀ p ∈ Submodule.span ℂ S, p ∈ Ideal.span S := by
    intro S p hp
    refine Submodule.span_induction (fun x hx => Ideal.subset_span hx) (Ideal.zero_mem _)
      (fun x y _ _ hx hy => Ideal.add_mem _ hx hy) (fun a x _ hx => ?_) hp
    rw [MvPolynomial.smul_eq_C_mul]
    exact Ideal.mul_mem_left _ _ hx
  refine ⟨b.toFinset, ?_, ?_⟩
  · simp only [Set.coe_toFinset]
    apply le_antisymm
    · exact Ideal.span_mono hbt
    · rw [Ideal.span_le]
      intro x hx
      apply key
      rw [hspan]
      exact Submodule.subset_span hx
  · have hW : Module.finrank ℂ (Submodule.span ℂ b) = b.toFinset.card :=
      finrank_span_set_eq_card hli
    have hle : Submodule.span ℂ t ≤ Submodule.span ℂ (Set.range g) := by
      have h1 : (1 : MvPolynomial (Fin d) ℂ) ∈ Submodule.span ℂ (Set.range g) := by
        have hqne : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
        have : (1 : MvPolynomial (Fin d) ℂ) = (q : ℂ)⁻¹ • ∑ j, g j := by
          rw [hsum, MvPolynomial.smul_eq_C_mul, ← MvPolynomial.C_mul, inv_mul_cancel₀ hqne, MvPolynomial.C_1]
        rw [this]
        exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ => Submodule.subset_span ⟨j, rfl⟩)
      rw [Submodule.span_le]
      rintro x ⟨j, rfl⟩
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨j, rfl⟩) h1
    have hnot : (1 : MvPolynomial (Fin d) ℂ) ∉ Submodule.span ℂ t := by
      intro h
      have h0 : ∀ p ∈ Submodule.span ℂ t, MvPolynomial.constantCoeff p = 0 := by
        intro p hp
        refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy => by simp [hx, hy])
          (fun a x _ hx => by simp [hx]) hp
        rintro x ⟨j, rfl⟩
        simp [hc j]
      simpa using h0 1 h
    have hlt : Submodule.span ℂ t < Submodule.span ℂ (Set.range g) := by
      refine lt_of_le_of_ne hle fun heq => hnot ?_
      rw [heq]
      have hqne : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
      have : (1 : MvPolynomial (Fin d) ℂ) = (q : ℂ)⁻¹ • ∑ j, g j := by
        rw [hsum, MvPolynomial.smul_eq_C_mul, ← MvPolynomial.C_mul, inv_mul_cancel₀ hqne, MvPolynomial.C_1]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ => Submodule.subset_span ⟨j, rfl⟩)
    haveI : FiniteDimensional ℂ (Submodule.span ℂ (Set.range g)) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
    have := Submodule.finrank_lt_finrank_of_lt hlt
    rw [← hspan, hW] at this
    omega

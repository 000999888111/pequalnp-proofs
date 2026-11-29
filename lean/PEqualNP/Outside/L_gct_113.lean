import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_113

theorem evalPerm (x : Fin 4 × Fin 4 → ℂ) :
    MvPolynomial.eval x (PEqualNP.Gct.permPoly ℂ 4) =
      ∑ σ : Equiv.Perm (Fin 4), ∏ i, x (σ i, i) := by
  simp [PEqualNP.Gct.permPoly, Matrix.permanent, Matrix.mvPolynomialX_apply]

theorem homog (c : ℂ) (x : Fin 4 × Fin 4 → ℂ) :
    MvPolynomial.eval (c • x) (PEqualNP.Gct.permPoly ℂ 4) =
      c ^ 4 * MvPolynomial.eval x (PEqualNP.Gct.permPoly ℂ 4) := by
  rw [evalPerm, evalPerm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, Fin.prod_univ_four]
  ring

theorem fd (t y : Fin 4 × Fin 4 → ℂ) :
    MvPolynomial.eval t (PEqualNP.Gct.permPoly ℂ 4) =
      5 * MvPolynomial.eval (t + y) (PEqualNP.Gct.permPoly ℂ 4)
      - 10 * MvPolynomial.eval (t + (2 : ℂ) • y) (PEqualNP.Gct.permPoly ℂ 4)
      + 10 * MvPolynomial.eval (t + (3 : ℂ) • y) (PEqualNP.Gct.permPoly ℂ 4)
      - 5 * MvPolynomial.eval (t + (4 : ℂ) • y) (PEqualNP.Gct.permPoly ℂ 4)
      + MvPolynomial.eval (t + (5 : ℂ) • y) (PEqualNP.Gct.permPoly ℂ 4) := by
  simp only [evalPerm, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.prod_univ_four]
  ring

theorem main : ∀ y : Fin 4 × Fin 4 → ℂ, MvPolynomial.eval y (PEqualNP.Gct.permPoly ℂ 4) = 0 → ((∀ L : Submodule ℂ (Fin 4 × Fin 4 → ℂ), (∀ t ∈ L, MvPolynomial.eval (y + t) (PEqualNP.Gct.permPoly ℂ 4) = 0) → Module.finrank ℂ L ≤ 6) ↔ (∀ W : Submodule ℂ (Fin 4 × Fin 4 → ℂ), y ∈ W → (∀ w ∈ W, MvPolynomial.eval w (PEqualNP.Gct.permPoly ℂ 4) = 0) → Module.finrank ℂ W ≤ 6)) := by
  intro y hy
  constructor
  · intro hA W hyW hW
    exact hA W (fun t ht => hW _ (W.add_mem hyW ht))
  · intro hB L hL
    have hk : ∀ t ∈ L, ∀ c : ℂ, c ≠ 0 →
        MvPolynomial.eval (t + c • y) (PEqualNP.Gct.permPoly ℂ 4) = 0 := by
      intro t ht c hc
      have e : t + c • y = c • (y + c⁻¹ • t) := by
        rw [smul_add, smul_smul, mul_inv_cancel₀ hc, one_smul, add_comm]
      rw [e, homog, hL _ (L.smul_mem _ ht), mul_zero]
    have hZ : ∀ t ∈ L, MvPolynomial.eval t (PEqualNP.Gct.permPoly ℂ 4) = 0 := by
      intro t ht
      rw [fd t y]
      have h1 := hk t ht 1 one_ne_zero
      rw [one_smul] at h1
      rw [h1, hk t ht 2 (by norm_num), hk t ht 3 (by norm_num), hk t ht 4 (by norm_num),
        hk t ht 5 (by norm_num)]
      ring
    have hWz : ∀ w ∈ L ⊔ Submodule.span ℂ {y},
        MvPolynomial.eval w (PEqualNP.Gct.permPoly ℂ 4) = 0 := by
      intro w hw
      obtain ⟨t, ht, z, hz, rfl⟩ := Submodule.mem_sup.1 hw
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hz
      by_cases ha : a = 0
      · subst ha
        rw [zero_smul, add_zero]
        exact hZ t ht
      · exact hk t ht a ha
    have hW := hB (L ⊔ Submodule.span ℂ {y})
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self y)) hWz
    exact (Submodule.finrank_mono le_sup_left).trans hW

end PEqualNP.Outside.L_gct_113

theorem PEqualNP.Outside.L_gct_113 : ∀ y : Fin 4 × Fin 4 → ℂ, MvPolynomial.eval y (PEqualNP.Gct.permPoly ℂ 4) = 0 → ((∀ L : Submodule ℂ (Fin 4 × Fin 4 → ℂ), (∀ t ∈ L, MvPolynomial.eval (y + t) (PEqualNP.Gct.permPoly ℂ 4) = 0) → Module.finrank ℂ L ≤ 6) ↔ (∀ W : Submodule ℂ (Fin 4 × Fin 4 → ℂ), y ∈ W → (∀ w ∈ W, MvPolynomial.eval w (PEqualNP.Gct.permPoly ℂ 4) = 0) → Module.finrank ℂ W ≤ 6)) :=
  PEqualNP.Outside.L_gct_113.main

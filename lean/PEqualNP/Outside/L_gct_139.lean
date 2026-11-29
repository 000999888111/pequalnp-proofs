import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_139

lemma S {K V V2 V3 : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V2]
    [Module K V2] [AddCommGroup V3] [Module K V3] [FiniteDimensional K V]
    [FiniteDimensional K V2]
    (f : V →ₗ[K] V2) (g : V2 →ₗ[K] V3) (hf : Function.Injective f) :
    Module.finrank K V + Module.finrank K (LinearMap.range g)
      ≤ Module.finrank K V2 + Module.finrank K (LinearMap.range (g.comp f)) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (g.comp f)
  have h2 := LinearMap.finrank_range_add_finrank_ker g
  have h3 : Module.finrank K (LinearMap.ker (g.comp f)) ≤ Module.finrank K (LinearMap.ker g) := by
    apply LinearMap.finrank_le_finrank_of_injective
      (f := LinearMap.codRestrict (LinearMap.ker g) (f.domRestrict (LinearMap.ker (g.comp f)))
        (fun x => by
          have h4 := x.2
          rw [LinearMap.mem_ker] at h4 ⊢
          exact h4))
    intro x y hxy
    have h5 := congrArg Subtype.val hxy
    simp only [LinearMap.codRestrict_apply, LinearMap.domRestrict_apply] at h5
    exact Subtype.ext (hf h5)
  omega

lemma core (F : Type) [Field F] (n r : ℕ) (b : Fin n) (A : Fin r → Fin n → F)
    (C D : Fin r → Fin n → Fin n → F)
    (hE : ∀ a b' c d : Fin n,
      ∑ l, A l a * C l b' c * D l b' d = if a = b' ∧ c = d then 1 else 0) :
    2 * n - 1 ≤ r := by
  classical
  obtain ⟨f, hf⟩ : ∃ f : (Fin n → F) →ₗ[F] (Fin r → F),
      ∀ φ l, f φ l = ∑ a, A l a * φ a :=
    ⟨Matrix.mulVecLin (Matrix.of fun l a => A l a), fun φ l => by
      simp [Matrix.mulVec, dotProduct]⟩
  obtain ⟨g, hg⟩ : ∃ g : (Fin r → F) →ₗ[F] (Fin n × Fin n → F),
      ∀ lam cd, g lam cd = ∑ l, C l b cd.1 * D l b cd.2 * lam l :=
    ⟨Matrix.mulVecLin (Matrix.of fun (cd : Fin n × Fin n) l => C l b cd.1 * D l b cd.2),
      fun lam cd => by simp [Matrix.mulVec, dotProduct]⟩
  have hfinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro φ h0
    funext b'
    calc φ b' = ∑ a, (∑ l, A l a * C l b' b * D l b' b) * φ a := by simp [hE]
      _ = ∑ l, C l b' b * D l b' b * (∑ a, A l a * φ a) := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro l _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a _
          ring
      _ = 0 := Finset.sum_eq_zero (fun l _ => by
          rw [← hf φ l, h0]
          simp)
  have hgf : ∀ φ : Fin n → F, g (f φ)
      = φ b • (fun cd : Fin n × Fin n => if cd.1 = cd.2 then (1 : F) else 0) := by
    intro φ
    funext cd
    rw [hg]
    simp only [hf]
    have h1 : ∀ l, C l b cd.1 * D l b cd.2 * ∑ a, A l a * φ a
        = ∑ a, φ a * (A l a * C l b cd.1 * D l b cd.2) := by
      intro l
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring
    rw [Finset.sum_congr rfl (fun l _ => h1 l), Finset.sum_comm]
    simp only [← Finset.mul_sum, hE]
    by_cases h : cd.1 = cd.2 <;> simp [h]
  have hI : (fun cd : Fin n × Fin n => if cd.1 = cd.2 then (1 : F) else 0) ≠ 0 := by
    intro h
    have h1 := congrFun h (b, b)
    simp at h1
  have hr1 : Module.finrank F (LinearMap.range (g.comp f)) ≤ 1 := by
    have hle : LinearMap.range (g.comp f)
        ≤ Submodule.span F {(fun cd : Fin n × Fin n => if cd.1 = cd.2 then (1 : F) else 0)} := by
      rintro _ ⟨φ, rfl⟩
      rw [LinearMap.comp_apply, hgf]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    exact (Submodule.finrank_mono hle).trans (finrank_span_singleton hI).le
  have hgs : ∀ l cd, g (Pi.single l 1) cd = C l b cd.1 * D l b cd.2 := by
    intro l cd
    rw [hg]
    simp [Pi.single_apply]
  have hspan : ∀ x : Fin n → F,
      x ∈ Submodule.span F {y : Fin n → F | ∃ l, D l b ≠ 0 ∧ y = C l b} := by
    intro x
    have hx : x = ∑ l, (A l b * ∑ d, x d * D l b d) • C l b := by
      funext c
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
      have h1 : ∀ l, (A l b * ∑ d, x d * D l b d) * C l b c
          = ∑ d, x d * (A l b * C l b c * D l b d) := by
        intro l
        rw [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro d _
        ring
      rw [Finset.sum_congr rfl (fun l _ => h1 l), Finset.sum_comm]
      simp only [← Finset.mul_sum, hE]
      simp
    rw [hx]
    apply Submodule.sum_mem
    intro l _
    by_cases hD : D l b = 0
    · have h2 : (A l b * ∑ d, x d * D l b d) = 0 := by simp [hD]
      rw [h2, zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, hD, rfl⟩)
  obtain ⟨bs, hb1, hb2, hb3⟩ :=
    exists_linearIndependent F {y : Fin n → F | ∃ l, D l b ≠ 0 ∧ y = C l b}
  have hfin : bs.Finite := (Set.finite_range (fun l => C l b)).subset (fun y hy => by
    obtain ⟨l, -, rfl⟩ := hb1 hy
    exact ⟨l, rfl⟩)
  haveI := hfin.fintype
  have hcard : Fintype.card bs = n := by
    have h1 := finrank_span_eq_card hb3
    have htop : Submodule.span F {y : Fin n → F | ∃ l, D l b ≠ 0 ∧ y = C l b} = ⊤ :=
      eq_top_iff.2 (fun x _ => hspan x)
    rw [Subtype.range_coe, hb2, htop, finrank_top, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin] at h1
    exact h1.symm
  have hl : ∀ x : bs, ∃ l, D l b ≠ 0 ∧ (x : Fin n → F) = C l b := fun x => hb1 x.2
  choose lf hlD hlC using hl
  have hw : LinearIndependent F (fun x : bs => g (Pi.single (lf x) 1)) := by
    rw [Fintype.linearIndependent_iff]
    intro μ hμ x0
    obtain ⟨d, hd⟩ : ∃ d, D (lf x0) b d ≠ 0 := by
      by_contra h
      push Not at h
      exact hlD x0 (funext h)
    have h1 : ∑ x : bs, (μ x * D (lf x) b d) • (x : Fin n → F) = 0 := by
      funext c
      have h2 := congrFun hμ (c, d)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hgs, Pi.zero_apply] at h2 ⊢
      rw [← h2]
      apply Finset.sum_congr rfl
      intro x _
      rw [hlC x]
      ring
    have h3 := Fintype.linearIndependent_iff.1 hb3 (fun x => μ x * D (lf x) b d) h1 x0
    exact (mul_eq_zero.1 h3).resolve_right hd
  have hrg : n ≤ Module.finrank F (LinearMap.range g) := by
    have h1 := finrank_span_eq_card hw
    rw [hcard] at h1
    have hle : Submodule.span F (Set.range fun x : bs => g (Pi.single (lf x) 1))
        ≤ LinearMap.range g := by
      rw [Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      exact ⟨_, rfl⟩
    have h6 := Submodule.finrank_mono hle
    omega
  have hS := S f g hfinj
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hS
  omega

theorem main : ∀ (F : Type) [Field F] (n r : ℕ), 1 ≤ n → PEqualNP.RiffleRank.RiffleRankLe r (PEqualNP.RiffleRank.pairId (Fin n) F) → 2 * n - 1 ≤ r := by
  intro F inst n r hn hR
  obtain ⟨gg, hg, hsum⟩ := hR
  have hg' : ∀ i, ∃ (A : Fin n → F) (C D : Fin n → Fin n → F),
      ∀ a b c d : Fin n, gg i a b c d = A a * C b c * D b d := hg
  choose A C D hACD using hg'
  refine core F n r ⟨0, hn⟩ A C D ?_
  intro a b' c d
  have h := hsum a b' c d
  simp only [hACD] at h
  rw [← h]
  rfl

end PEqualNP.Outside.L_gct_139

theorem PEqualNP.Outside.L_gct_139 : ∀ (F : Type) [Field F] (n r : ℕ), 1 ≤ n → PEqualNP.RiffleRank.RiffleRankLe r (PEqualNP.RiffleRank.pairId (Fin n) F) → 2 * n - 1 ≤ r :=
  PEqualNP.Outside.L_gct_139.main

import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_167

lemma T {k V W Z : Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] [AddCommGroup Z] [Module k Z] (β : V →ₗ[k] W →ₗ[k] Z) {ι : Type} [Fintype ι]
    (x : ι → V) (w : ι → W) (h : ∀ χ : V →ₗ[k] k, ∑ i, χ (x i) • w i = 0) :
    ∑ i, β (x i) (w i) = 0 := by
  classical
  obtain ⟨J, ⟨b⟩⟩ : ∃ J : Type, Nonempty (Module.Basis J k V) :=
    ⟨_, ⟨Module.Basis.ofVectorSpace k V⟩⟩
  obtain ⟨s, hs⟩ : ∃ s : Finset J, ∀ i, (b.repr (x i)).support ⊆ s :=
    ⟨Finset.univ.biUnion (fun i => (b.repr (x i)).support), fun i =>
      Finset.subset_biUnion_of_mem (fun i => (b.repr (x i)).support) (Finset.mem_univ i)⟩
  have hx : ∀ i, x i = ∑ j ∈ s, b.repr (x i) j • b j := by
    intro i
    have h1 := b.linearCombination_repr (x i)
    rw [Finsupp.linearCombination_apply] at h1
    exact h1.symm.trans
      (Finsupp.sum_of_support_subset _ (hs i) _ (fun j _ => zero_smul _ _))
  have hj : ∀ j, ∑ i, b.repr (x i) j • w i = 0 := by
    intro j
    have h2 := h (b.coord j)
    simpa only [Module.Basis.coord_apply] using h2
  have h3 : ∀ i, β (x i) (w i) = ∑ j ∈ s, b.repr (x i) j • β (b j) (w i) := by
    intro i
    conv_lhs => rw [hx i]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [Finset.sum_congr rfl (fun i _ => h3 i), Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  have h4 : ∑ i, b.repr (x i) j • β (b j) (w i) = β (b j) (∑ i, b.repr (x i) j • w i) := by
    simp only [map_sum, map_smul]
  rw [h4, hj, map_zero]

lemma idl {K : Type} [Field K] (O : ValuationSubring K) (x o : K)
    (hx : x = 0 ∨ x⁻¹ ∉ O) (ho : o ∈ O) : x * o = 0 ∨ (x * o)⁻¹ ∉ O := by
  by_cases h0 : x * o = 0
  · exact Or.inl h0
  · right
    intro h
    have hx0 : x ≠ 0 := left_ne_zero_of_mul h0
    have h1 : x⁻¹ * (x * o) = o := by rw [← mul_assoc, inv_mul_cancel₀ hx0, one_mul]
    have h2 : x⁻¹ = o * (x * o)⁻¹ := (eq_mul_inv_iff_mul_eq₀ h0).2 h1
    apply hx.resolve_left hx0
    rw [h2]
    exact mul_mem ho h

lemma addl {K : Type} [Field K] (O : ValuationSubring K) (x y : K)
    (hx : x = 0 ∨ x⁻¹ ∉ O) (hy : y = 0 ∨ y⁻¹ ∉ O) : x + y = 0 ∨ (x + y)⁻¹ ∉ O := by
  by_cases hx0 : x = 0
  · rw [hx0, zero_add]
    exact hy
  by_cases hy0 : y = 0
  · rw [hy0, add_zero]
    exact hx
  by_cases hs : x + y = 0
  · exact Or.inl hs
  right
  intro h
  rcases O.mem_or_inv_mem (x * y⁻¹) with h1 | h1
  · apply hy.resolve_left hy0
    have h2 : y⁻¹ * (x + y) = x * y⁻¹ + 1 := by
      rw [mul_add, inv_mul_cancel₀ hy0, mul_comm]
    rw [(eq_mul_inv_iff_mul_eq₀ hs).2 h2]
    exact mul_mem (add_mem h1 (one_mem O)) h
  · apply hx.resolve_left hx0
    have h2 : x⁻¹ * (x + y) = (x * y⁻¹)⁻¹ + 1 := by
      rw [mul_inv_rev, inv_inv, mul_add, inv_mul_cancel₀ hx0]
      ring
    rw [(eq_mul_inv_iff_mul_eq₀ hs).2 h2]
    exact mul_mem (add_mem h1 (one_mem O)) h

lemma key (K : Type) [Field K] [Algebra ℂ K] (O : ValuationSubring K)
    (hO : ∀ r : ℂ, algebraMap ℂ K r ∈ O) (ι : Type) [Fintype ι] (e : ι → K)
    (he : ∀ i, e i ≠ 0) (i0 : ι) (hi0 : e i0 ∉ O) (c : ℂ)
    (hcon : ∀ φ : K →ₗ[ℂ] ℂ,
      ∑ i, algebraMap ℂ K (φ (e i)) * (e i)⁻¹ = algebraMap ℂ K (c * φ 1)) : False := by
  classical
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun i => O.valuation (e i))
    ⟨i0, Finset.mem_univ _⟩
  have hvm : O.valuation (e m) ≠ 0 := (Valuation.ne_zero_iff _).2 (he m)
  have ht : ∀ i, e i * (e m)⁻¹ ∈ O := by
    intro i
    rw [← O.valuation_le_one_iff, map_mul, map_inv₀]
    calc O.valuation (e i) * (O.valuation (e m))⁻¹
        ≤ O.valuation (e m) * (O.valuation (e m))⁻¹ :=
          by
            gcongr
            exact hm i (Finset.mem_univ i)
      _ = 1 := mul_inv_cancel₀ hvm
  have hem : e m ∉ O := by
    intro h
    apply hi0
    have h1 := mul_mem (ht i0) h
    rwa [inv_mul_cancel_right₀ (he m)] at h1
  have hs : (e m)⁻¹ ∈ O := (O.mem_or_inv_mem (e m)).resolve_left hem
  obtain ⟨N, hN⟩ : ∃ N : Submodule ℂ K, ∀ x, x ∈ N ↔ (x ∈ O ∧ (x = 0 ∨ x⁻¹ ∉ O)) :=
    ⟨{ carrier := {x | x ∈ O ∧ (x = 0 ∨ x⁻¹ ∉ O)}, add_mem' := fun {x y} hx hy =>
         ⟨add_mem hx.1 hy.1, addl O x y hx.2 hy.2⟩
       zero_mem' := ⟨zero_mem O, Or.inl rfl⟩
       smul_mem' := fun r x hx => by
         show r • x ∈ O ∧ (r • x = 0 ∨ (r • x)⁻¹ ∉ O)
         rw [Algebra.smul_def, mul_comm]
         exact ⟨mul_mem hx.1 (hO r), idl O x _ hx.2 (hO r)⟩ }, fun x => Iff.rfl⟩
  have hNO : ∀ x ∈ N, ∀ o ∈ O, x * o ∈ N := by
    intro x hx o ho
    rw [hN] at hx ⊢
    exact ⟨mul_mem hx.1 ho, idl O x o hx.2 ho⟩
  have hsN : (e m)⁻¹ ∈ N := by
    rw [hN]
    exact ⟨hs, Or.inr (by rwa [inv_inv])⟩
  have h1N : (1 : K) ∉ N := by
    rw [hN]
    rintro ⟨-, h | h⟩
    · exact one_ne_zero h
    · exact h (by
        rw [inv_one]
        exact one_mem O)
  obtain ⟨gl, hgl⟩ :=
    LinearMap.exists_leftInverse_of_injective N.subtype (Submodule.ker_subtype N)
  obtain ⟨P, hP1, hP2⟩ : ∃ P : K →ₗ[ℂ] K, (∀ x ∈ N, P x = 0) ∧ ∀ x, x - P x ∈ N := by
    refine ⟨LinearMap.id - N.subtype.comp gl, ?_, ?_⟩
    · intro x hx
      have h2 : gl x = ⟨x, hx⟩ := LinearMap.congr_fun hgl ⟨x, hx⟩
      simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
        Submodule.subtype_apply]
      rw [h2]
      exact sub_self x
    · intro x
      simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
        Submodule.subtype_apply, sub_sub_cancel]
      exact (gl x).2
  have hw : ∀ i, e i * (e m)⁻¹ ∉ N → (e i * (e m)⁻¹)⁻¹ ∈ O := by
    intro i hi
    by_contra h
    exact hi ((hN _).2 ⟨ht i, Or.inr h⟩)
  have htne : ∀ i, e i * (e m)⁻¹ ≠ 0 := fun i => mul_ne_zero (he i) (inv_ne_zero (he m))
  have hT := T (LinearMap.mul ℂ K) (fun i => P (e i * (e m)⁻¹))
    (fun i => if e i * (e m)⁻¹ ∈ N then 0 else (e i * (e m)⁻¹)⁻¹) (by
      intro χ
      have h1 := hcon ((χ.comp P).comp (LinearMap.mulRight ℂ (e m)⁻¹))
      simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, one_mul, hP1 _ hsN, map_zero,
        mul_zero] at h1
      have h2 : ∀ i, χ (P (e i * (e m)⁻¹))
          • (if e i * (e m)⁻¹ ∈ N then (0 : K) else (e i * (e m)⁻¹)⁻¹)
          = algebraMap ℂ K (χ (P (e i * (e m)⁻¹))) * (e i)⁻¹ * e m := by
        intro i
        split_ifs with hi
        · rw [hP1 _ hi]
          simp
        · rw [Algebra.smul_def, mul_inv_rev, inv_inv]
          ring
      rw [Finset.sum_congr rfl (fun i _ => h2 i), ← Finset.sum_mul, h1, zero_mul])
  simp only [LinearMap.mul_apply'] at hT
  have hsum : ∑ i, (e i * (e m)⁻¹)
      * (if e i * (e m)⁻¹ ∈ N then (0 : K) else (e i * (e m)⁻¹)⁻¹) ∈ N := by
    have h5 : ∑ i, (e i * (e m)⁻¹)
        * (if e i * (e m)⁻¹ ∈ N then (0 : K) else (e i * (e m)⁻¹)⁻¹)
        = ∑ i, (e i * (e m)⁻¹ - P (e i * (e m)⁻¹))
          * (if e i * (e m)⁻¹ ∈ N then (0 : K) else (e i * (e m)⁻¹)⁻¹) := by
      simp only [sub_mul, Finset.sum_sub_distrib, hT, sub_zero]
    rw [h5]
    apply Submodule.sum_mem
    intro i _
    apply hNO _ (hP2 _)
    split_ifs with hi
    · exact zero_mem O
    · exact hw i hi
  have h6 : ∑ i, (e i * (e m)⁻¹)
      * (if e i * (e m)⁻¹ ∈ N then (0 : K) else (e i * (e m)⁻¹)⁻¹)
      = ((Finset.univ.filter (fun i => e i * (e m)⁻¹ ∉ N)).card : K) := by
    rw [← Finset.sum_boole]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : e i * (e m)⁻¹ ∈ N
    · rw [if_pos hi, mul_zero, if_neg (not_not.2 hi)]
    · rw [if_neg hi, if_pos hi, mul_inv_cancel₀ (htne i)]
  rw [h6] at hsum
  have hq : (Finset.univ.filter (fun i => e i * (e m)⁻¹ ∉ N)).card ≠ 0 := by
    apply Finset.card_ne_zero_of_mem (a := m)
    rw [Finset.mem_filter, mul_inv_cancel₀ (he m)]
    exact ⟨Finset.mem_univ m, h1N⟩
  obtain ⟨q, hq'⟩ : ∃ q : ℕ, q = (Finset.univ.filter (fun i => e i * (e m)⁻¹ ∉ N)).card :=
    ⟨_, rfl⟩
  rw [← hq'] at hsum hq
  rw [hN] at hsum
  have hqK : (q : K) = algebraMap ℂ K (q : ℂ) := (map_natCast (algebraMap ℂ K) q).symm
  rcases hsum.2 with h | h
  · rw [hqK] at h
    have h7 := (map_eq_zero (algebraMap ℂ K)).1 h
    exact hq (Nat.cast_eq_zero.1 h7)
  · apply h
    rw [hqK, ← map_inv₀]
    exact hO _

theorem main : ∀ (K : Type) [Field K] [Algebra ℂ K] (O : ValuationSubring K), (∀ r : ℂ, algebraMap ℂ K r ∈ O) → ∀ (ι : Type) [Fintype ι] (e : ι → K), (∀ i, e i ≠ 0) → (∃ i, e i ∉ O) → ∀ c : ℂ, ∃ φ : K →ₗ[ℂ] ℂ, ∑ i, algebraMap ℂ K (φ (e i)) * (e i)⁻¹ ≠ algebraMap ℂ K (c * φ 1) := by
  intro K instF instA O hO ι instFin e he hout c
  by_contra hcon
  push Not at hcon
  obtain ⟨i0, hi0⟩ := hout
  exact key K O hO ι e he i0 hi0 c hcon

end PEqualNP.Outside.L_gct_167

theorem PEqualNP.Outside.L_gct_167 : ∀ (K : Type) [Field K] [Algebra ℂ K] (O : ValuationSubring K), (∀ r : ℂ, algebraMap ℂ K r ∈ O) → ∀ (ι : Type) [Fintype ι] (e : ι → K), (∀ i, e i ≠ 0) → (∃ i, e i ∉ O) → ∀ c : ℂ, ∃ φ : K →ₗ[ℂ] ℂ, ∑ i, algebraMap ℂ K (φ (e i)) * (e i)⁻¹ ≠ algebraMap ℂ K (c * φ 1) :=
  PEqualNP.Outside.L_gct_167.main

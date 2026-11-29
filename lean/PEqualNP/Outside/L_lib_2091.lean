import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2091
open Module Polynomial

section nec
variable {E : Type} [Field E] [Algebra (ZMod 2) E] [FiniteDimensional (ZMod 2) E]

theorem exists_h (U : Submodule (ZMod 2) E) (h4 : finrank (ZMod 2) U < finrank (ZMod 2) E)
    (h2 : finrank (ZMod 2) E ≤ 2 * finrank (ZMod 2) U) :
    ∃ h : E, ∀ x : E, ∃ u ∈ U, ∃ u' ∈ U, x = u + h * u' := by
  classical
  have : Finite E := Module.finite_of_finite (ZMod 2)
  set W := (Algebra.traceForm (ZMod 2) E).orthogonal U with hW
  have hWf : finrank (ZMod 2) W = finrank (ZMod 2) E - finrank (ZMod 2) U :=
    LinearMap.BilinForm.finrank_orthogonal (traceForm_nondegenerate (ZMod 2) E) U
  have hmemW : ∀ b, b ∈ W ↔ ∀ s ∈ U, Algebra.trace (ZMod 2) E (s * b) = 0 := by
    intro b
    rw [hW, LinearMap.BilinForm.mem_orthogonal_iff]
    rfl
  have hWpos : 0 < finrank (ZMod 2) W := by omega
  obtain ⟨w0, hw0⟩ := Module.finrank_pos_iff_exists_ne_zero.1 hWpos
  let f : W × W → E := fun p => (p.1 : E) * (p.2 : E)⁻¹
  have hninj : ¬ Function.Injective f := by
    intro hinj
    have h1 : ((0 : W), (0 : W)) = ((0 : W), w0) := hinj (by simp [f])
    exact hw0 (Prod.ext_iff.1 h1).2.symm
  have hcard : Nat.card (W × W) ≤ Nat.card E := by
    rw [Nat.card_prod, Module.natCard_eq_pow_finrank (K := ZMod 2) (V := W),
      Module.natCard_eq_pow_finrank (K := ZMod 2) (V := E), ← pow_add, hWf]
    apply Nat.pow_le_pow_right
    · simp
    · omega
  have hnsurj : ¬ Function.Surjective f := fun hs =>
    hninj (hs.bijective_of_nat_card_le hcard).1
  obtain ⟨h, hh⟩ : ∃ h, ∀ p, f p ≠ h := by
    by_contra hc
    apply hnsurj
    intro y
    by_contra hy
    exact hc ⟨y, fun p hp => hy ⟨p, hp⟩⟩
  refine ⟨h, ?_⟩
  set T := U ⊔ U.map (LinearMap.mulLeft (ZMod 2) h) with hT
  have hTf : finrank (ZMod 2) ((Algebra.traceForm (ZMod 2) E).orthogonal T)
      = finrank (ZMod 2) E - finrank (ZMod 2) T :=
    LinearMap.BilinForm.finrank_orthogonal (traceForm_nondegenerate (ZMod 2) E) T
  have hbot : (Algebra.traceForm (ZMod 2) E).orthogonal T = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hx' : ∀ s ∈ T, Algebra.trace (ZMod 2) E (s * x) = 0 := by
      rw [LinearMap.BilinForm.mem_orthogonal_iff] at hx
      exact hx
    by_contra hx0
    have hxW : x ∈ W := (hmemW x).2 fun s hs => hx' s (Submodule.mem_sup_left hs)
    have hhxW : h * x ∈ W := (hmemW _).2 fun s hs => by
      have := hx' (h * s) (Submodule.mem_sup_right (Submodule.mem_map_of_mem (f := LinearMap.mulLeft (ZMod 2) h) hs))
      rw [← this]
      congr 1
      ring
    apply hh (⟨h * x, hhxW⟩, ⟨x, hxW⟩)
    simp only [f]
    field_simp
  have hTtop : T = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h1 := Submodule.finrank_le T
    rw [hbot, finrank_bot] at hTf
    omega
  intro x
  have hx : x ∈ T := by rw [hTtop]; exact Submodule.mem_top
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
  obtain ⟨u', hu', rfl⟩ := Submodule.mem_map.1 hz
  exact ⟨y, hy, u', hu', rfl⟩

noncomputable def A0 : Fin 4 → Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  ![!![1, 0; 0, 0], !![0, 1; 0, 0], !![0, 0; 1, 0], !![0, 0; 0, 1]]

theorem A0_li : LinearIndependent (ZMod 2) A0 := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h00 := congrFun (congrFun hg 0) 0
  have h01 := congrFun (congrFun hg 0) 1
  have h10 := congrFun (congrFun hg 1) 0
  have h11 := congrFun (congrFun hg 1) 1
  simp [Fin.sum_univ_four, A0] at h00 h01 h10 h11
  intro i
  fin_cases i <;> assumption

theorem nec (U : Submodule (ZMod 2) E) (a : Fin 4 → E)
    (hli : LinearIndependent (ZMod 2) (fun i => U.mkQ (a i)))
    (hdet : ∀ A : Fin 4 → Matrix (Fin 2) (Fin 2) (ZMod 2), LinearIndependent (ZMod 2) A →
        ∀ V : Matrix (Fin 2) (Fin 2) E, (∀ i j, V i j ∈ U) →
          Matrix.det ((fun i j => (∑ p, a p * algebraMap (ZMod 2) E (A p i j)) + V i j :
            Matrix (Fin 2) (Fin 2) E)) ≠ 0) :
    finrank (ZMod 2) U + 4 ≤ finrank (ZMod 2) E ∧ 2 * finrank (ZMod 2) U < finrank (ZMod 2) E := by
  have h1 : finrank (ZMod 2) U + 4 ≤ finrank (ZMod 2) E := by
    have := hli.fintype_card_le_finrank
    have h2 := Submodule.finrank_quotient_add_finrank U
    simp only [Fintype.card_fin] at this
    omega
  refine ⟨h1, ?_⟩
  by_contra hc
  obtain ⟨h, hh⟩ := exists_h U (by omega) (by omega)
  let x : Fin 2 → Fin 2 → E := fun i j => ∑ p, a p * algebraMap (ZMod 2) E (A0 p i j)
  have key : ∀ i, ∃ u ∈ U, ∃ u' ∈ U, x i 1 - h * x i 0 = u + h * u' := fun i => hh _
  choose u hu u' hu' huu using key
  refine hdet A0 A0_li (fun i j => if j = 0 then u' i else - u i) ?_ ?_
  · intro i j
    split_ifs
    · exact hu' i
    · exact U.neg_mem (hu i)
  · refine (Matrix.det_fin_two _).trans ?_
    beta_reduce
    have e : ∀ i, x i 1 + (- u i) = h * (x i 0 + u' i) := by
      intro i
      have := huu i
      linear_combination this
    have e0 := e 0
    have e1 := e 1
    simp only [x] at e0 e1
    simp only [Fin.isValue, if_true, one_ne_zero, if_false]
    rw [e0, e1]
    ring

end nec

section suf
variable {E : Type} [Field E] [Algebra (ZMod 2) E] [FiniteDimensional (ZMod 2) E]

noncomputable def L (a : Fin 4 → ZMod 2) (r : (ZMod 2)[X]) : (ZMod 2)[X] :=
  C (a 0) + C (a 1) * X + C (a 2) * X ^ 3 + C (a 3) * X ^ 5 + X ^ 6 * r

theorem L_coeff (a : Fin 4 → ZMod 2) (r : (ZMod 2)[X]) :
    (L a r).coeff 0 = a 0 ∧ (L a r).coeff 1 = a 1 ∧ (L a r).coeff 3 = a 2 ∧
      (L a r).coeff 5 = a 3 := by
  unfold L
  simp [coeff_X_pow_mul', coeff_C]

theorem L_mul_coeff (a b : Fin 4 → ZMod 2) (r r' : (ZMod 2)[X]) :
    (L a r * L b r').coeff 1 = a 0 * b 1 + a 1 * b 0 ∧
    (L a r * L b r').coeff 3 = a 0 * b 2 + a 2 * b 0 ∧
    (L a r * L b r').coeff 5 = a 0 * b 3 + a 3 * b 0 := by
  have e : L a r * L b r' = C (a 0 * b 0) + C (a 0 * b 1 + a 1 * b 0) * X
      + C (a 1 * b 1) * X ^ 2 + C (a 0 * b 2 + a 2 * b 0) * X ^ 3
      + C (a 1 * b 2 + a 2 * b 1) * X ^ 4 + C (a 0 * b 3 + a 3 * b 0) * X ^ 5
      + X ^ 6 * (C (a 1 * b 3 + a 3 * b 1 + a 2 * b 2) + C (a 2 * b 3 + a 3 * b 2) * X ^ 2
        + C (a 3 * b 3) * X ^ 4
        + r * (C (b 0) + C (b 1) * X + C (b 2) * X ^ 3 + C (b 3) * X ^ 5)
        + (C (a 0) + C (a 1) * X + C (a 2) * X ^ 3 + C (a 3) * X ^ 5) * r'
        + X ^ 6 * r * r') := by
    unfold L
    simp only [map_add, map_mul]
    ring
  rw [e]
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, coeff_X_pow_mul']
  simp

theorem L_natDegree (a : Fin 4 → ZMod 2) (r : (ZMod 2)[X]) (s : ℕ)
    (hr : r ∈ degreeLT (ZMod 2) s) : (L a r).natDegree ≤ s + 5 := by
  have h6 : (X ^ 6 * r).natDegree ≤ s + 5 := by
    by_cases hr0 : r = 0
    · simp [hr0]
    · rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hr0, natDegree_X_pow]
      have := (natDegree_lt_iff_degree_lt hr0).2 (mem_degreeLT.1 hr)
      omega
  unfold L
  refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
    (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le ?_ ?_) ?_) ?_) h6
  · exact (natDegree_C _).le.trans (Nat.zero_le _)
  · exact (natDegree_C_mul_le _ _).trans (natDegree_X_le.trans (by omega))
  · exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  · exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

theorem aeval_L (t : E) (a : Fin 4 → ZMod 2) (r : (ZMod 2)[X]) :
    aeval t (L a r) = (∑ p, (![1, t, t ^ 3, t ^ 5] : Fin 4 → E) p * algebraMap (ZMod 2) E (a p))
      + aeval t (X ^ 6 * r) := by
  unfold L
  simp [Fin.sum_univ_four]
  ring

theorem key (t : E) (ht : (minpoly (ZMod 2) t).natDegree = finrank (ZMod 2) E)
    (Q : (ZMod 2)[X]) (hQ : Q.natDegree < finrank (ZMod 2) E) (h0 : aeval t Q = 0) : Q = 0 :=
  Polynomial.eq_zero_of_dvd_of_natDegree_lt (minpoly.dvd _ t h0) (by omega)

theorem exists_gen : ∃ t : E, (minpoly (ZMod 2) t).natDegree = finrank (ZMod 2) E := by
  let pb := Field.powerBasisOfFiniteOfSeparable (ZMod 2) E
  exact ⟨pb.gen, by rw [pb.natDegree_minpoly, pb.finrank]⟩

theorem polar (A : Fin 4 → Matrix (Fin 2) (Fin 2) (ZMod 2)) (hA : LinearIndependent (ZMod 2) A) :
    ∃ k : Fin 4, k ≠ 0 ∧ A 0 0 0 * A k 1 1 + A k 0 0 * A 0 1 1
      - (A 0 0 1 * A k 1 0 + A k 0 1 * A 0 1 0) ≠ 0 := by
  by_contra hc
  have hc' : ∀ k : Fin 4, k ≠ 0 → A 0 0 0 * A k 1 1 + A k 0 0 * A 0 1 1
      - (A 0 0 1 * A k 1 0 + A k 0 1 * A 0 1 0) = 0 := by
    intro k hk
    by_contra h
    exact hc ⟨k, hk, h⟩
  let ℓ : Matrix (Fin 2) (Fin 2) (ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun N => A 0 0 0 * N 1 1 + N 0 0 * A 0 1 1 - (A 0 0 1 * N 1 0 + N 0 1 * A 0 1 0)
      map_add' := by
        intro M N
        simp only [Matrix.add_apply]
        ring
      map_smul' := by
        intro c M
        simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  have hℓ : ∀ N, ℓ N = A 0 0 0 * N 1 1 + N 0 0 * A 0 1 1 - (A 0 0 1 * N 1 0 + N 0 1 * A 0 1 0) :=
    fun N => rfl
  have hk : ∀ k, ℓ (A k) = 0 := by
    intro k
    by_cases hk0 : k = 0
    · subst hk0
      rw [hℓ]
      generalize A 0 0 0 = x
      generalize A 0 1 1 = y
      generalize A 0 0 1 = z
      generalize A 0 1 0 = w
      revert x y z w
      decide
    · rw [hℓ]
      exact hc' k hk0
  have htop : Submodule.span (ZMod 2) (Set.range A) = ⊤ :=
    hA.span_eq_top_of_card_eq_finrank' (by simp [Module.finrank_matrix])
  have hle : Submodule.span (ZMod 2) (Set.range A) ≤ LinearMap.ker ℓ := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact hk k
  have hall : ∀ N, ℓ N = 0 := by
    intro N
    have : N ∈ Submodule.span (ZMod 2) (Set.range A) := by rw [htop]; exact Submodule.mem_top
    exact hle this
  have e11 := hall !![0, 0; 0, 1]
  have e00 := hall !![1, 0; 0, 0]
  have e10 := hall !![0, 0; 1, 0]
  have e01 := hall !![0, 1; 0, 0]
  rw [hℓ] at e11 e00 e10 e01
  simp at e11 e00 e10 e01
  apply hA.ne_zero 0
  ext i j
  fin_cases i <;> fin_cases j <;> simp [e11, e00, e10, e01]

theorem suf (s : ℕ) (hs : 2 * s + 11 ≤ finrank (ZMod 2) E) :
    ∃ (U : Submodule (ZMod 2) E) (a : Fin 4 → E),
      finrank (ZMod 2) U = s ∧ LinearIndependent (ZMod 2) (fun i => U.mkQ (a i)) ∧
      ∀ A : Fin 4 → Matrix (Fin 2) (Fin 2) (ZMod 2), LinearIndependent (ZMod 2) A →
        ∀ V : Matrix (Fin 2) (Fin 2) E, (∀ i j, V i j ∈ U) →
          Matrix.det ((fun i j => (∑ p, a p * algebraMap (ZMod 2) E (A p i j)) + V i j :
            Matrix (Fin 2) (Fin 2) E)) ≠ 0 := by
  obtain ⟨t, ht⟩ := exists_gen (E := E)
  let ψ : degreeLT (ZMod 2) s →ₗ[ZMod 2] E :=
    ((aeval t).toLinearMap ∘ₗ LinearMap.mulLeft (ZMod 2) (X ^ 6 : (ZMod 2)[X])) ∘ₗ
      (degreeLT (ZMod 2) s).subtype
  have hψ : ∀ p, ψ p = aeval t (X ^ 6 * (p : (ZMod 2)[X])) := fun p => rfl
  have hLz : ∀ r : (ZMod 2)[X], L (fun _ => 0) r = X ^ 6 * r := by
    intro r
    unfold L
    simp
  have hinj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro p hp
    have h1 : X ^ 6 * (p : (ZMod 2)[X]) = 0 := by
      refine key t ht _ ?_ (by rw [← hψ]; exact hp)
      have := L_natDegree (fun _ => 0) _ s p.2
      rw [hLz] at this
      omega
    have h2 : (p : (ZMod 2)[X]) = 0 := by
      rcases mul_eq_zero.1 h1 with h | h
      · exact absurd h (pow_ne_zero _ X_ne_zero)
      · exact h
    exact Subtype.ext h2
  refine ⟨LinearMap.range ψ, ![1, t, t ^ 3, t ^ 5], ?_, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj hinj, (degreeLTEquiv (ZMod 2) s).finrank_eq,
      Module.finrank_fin_fun]
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have h1 : ∑ i, (![1, t, t ^ 3, t ^ 5] : Fin 4 → E) i * algebraMap (ZMod 2) E (g i)
        ∈ LinearMap.range ψ := by
      rw [← Submodule.Quotient.mk_eq_zero, ← hg, ← Submodule.mkQ_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← map_smul, Algebra.smul_def, mul_comm]
    obtain ⟨p, hp⟩ := h1
    have hQ : L g (-(p : (ZMod 2)[X])) = 0 := by
      refine key t ht _ (lt_of_le_of_lt (L_natDegree g _ s (neg_mem p.2)) (by omega)) ?_
      rw [aeval_L, ← hp, hψ]
      simp
    have hco := L_coeff g (-(p : (ZMod 2)[X]))
    rw [hQ] at hco
    simp only [coeff_zero] at hco
    obtain ⟨h0, h1, h2, h3⟩ := hco
    intro i
    fin_cases i
    · exact h0.symm
    · exact h1.symm
    · exact h2.symm
    · exact h3.symm
  · intro A hA V hV
    choose R hR using fun i j => hV i j
    let P : Fin 2 → Fin 2 → (ZMod 2)[X] := fun i j => L (fun p => A p i j) (R i j)
    have hP : ∀ i j, (∑ p, (![1, t, t ^ 3, t ^ 5] : Fin 4 → E) p * algebraMap (ZMod 2) E (A p i j))
        + V i j = aeval t (P i j) := by
      intro i j
      rw [aeval_L, ← hR i j, hψ]
    have hPd : ∀ i j, (P i j).natDegree ≤ s + 5 := fun i j => L_natDegree _ _ s (R i j).2
    intro hdet
    have hdet' := (Matrix.det_fin_two _).symm.trans hdet
    beta_reduce at hdet'
    rw [hP, hP, hP, hP, ← map_mul, ← map_mul, ← map_sub] at hdet'
    have hQ := key t ht _ (lt_of_le_of_lt (natDegree_sub_le_of_le
      (natDegree_mul_le_of_le (hPd 0 0) (hPd 1 1)) (natDegree_mul_le_of_le (hPd 0 1) (hPd 1 0)))
      (by omega)) hdet'
    obtain ⟨k, hk0, hk⟩ := polar A hA
    have c1 := L_mul_coeff (fun p => A p 0 0) (fun p => A p 1 1) (R 0 0) (R 1 1)
    have c2 := L_mul_coeff (fun p => A p 0 1) (fun p => A p 1 0) (R 0 1) (R 1 0)
    have q : ∀ n, (P 0 0 * P 1 1).coeff n - (P 0 1 * P 1 0).coeff n = 0 := by
      intro n
      rw [← coeff_sub, hQ, coeff_zero]
    have q1 := q 1
    have q3 := q 3
    have q5 := q 5
    simp only [P] at q1 q3 q5
    rw [c1.1, c2.1] at q1
    rw [c1.2.1, c2.2.1] at q3
    rw [c1.2.2, c2.2.2] at q5
    fin_cases k
    · exact hk0 rfl
    · exact hk q1
    · exact hk q3
    · exact hk q5

end suf

end PEqualNP.Outside.L_lib_2091


theorem PEqualNP.Outside.L_lib_2091 : (let F := ZMod 2
∀ (E : Type) [Field E] [Algebra F E] [FiniteDimensional F E],
  let d := Module.finrank F E
  ∀ s : ℕ,
    let possible := ∃ (U : Submodule F E) (a : Fin 4 → E),
      Module.finrank F U = s ∧ LinearIndependent F (fun i => U.mkQ (a i)) ∧
      ∀ A : Fin 4 → Matrix (Fin 2) (Fin 2) F, LinearIndependent F A →
        ∀ V : Matrix (Fin 2) (Fin 2) E, (∀ i j, V i j ∈ U) →
          let X : Matrix (Fin 2) (Fin 2) E := fun i j =>
            (∑ p, a p * algebraMap F E (A p i j)) + V i j
          X.det ≠ 0
    (2*s+11 ≤ d → possible) ∧ (possible → s+4 ≤ d ∧ 2*s < d)) := by
  intro F E _ _ _ d s possible
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact PEqualNP.Outside.L_lib_2091.suf s h
  · obtain ⟨U, a, hU, hli, hdet⟩ := h
    have h1 := PEqualNP.Outside.L_lib_2091.nec U a hli hdet
    rw [hU] at h1
    exact h1

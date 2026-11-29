import Mathlib
import PEqualNP.Defs
import PEqualNP.Outside.L_meta_29768

namespace PEqualNP.Outside.L_meta_60488

open Module

private abbrev F := ZMod 2
private abbrev W4 := F × F × F × F

private def q (v : W4) : F := (1 + v.1) * (1 + v.2.1) + v.2.2.1 * v.2.2.2

private def G1 : W4 := (1,1,0,1)
private def G2 : W4 := (1,1,1,0)
private def G3 : W4 := (0,1,0,0)
private def G4 : W4 := (1,0,0,0)

private def z10 : Fin 10 → W4 := ![G1, G2, G3, G4, G1+G2, G1+G3, G1+G4, G2+G3, G2+G4, G3+G4]
private def gc : Fin 4 → W4 := ![G1, G3, G4, G2+G3]
private def pp (b : Bool) : W4 := if b then G2+G3+G4 else G2

private theorem z10_inj : Function.Injective z10 := by decide +kernel
private theorem gc_inj : Function.Injective gc := by decide +kernel
private theorem pp_inj : Function.Injective pp := by decide +kernel
private theorem z10_ne : ∀ m, z10 m ≠ 0 := by decide +kernel
private theorem gc_ne : ∀ m, gc m ≠ 0 := by decide +kernel
private theorem pp_ne : ∀ b, pp b ≠ 0 := by decide +kernel
private theorem gc_pp : ∀ m b, gc m ≠ pp b := by decide +kernel
private theorem q_zero : q 0 ≠ 0 := by decide +kernel
private theorem zmod2_cases (t : F) : t = 0 ∨ t = 1 := by revert t; decide +kernel

private theorem fz1 : ∀ m, q (z10 m + (0:F) • G2) = 0 := by decide +kernel
private theorem fz2 : ∀ m (ρ : F), q (gc m + ρ • G2) = 0 := by decide +kernel
private theorem fz3 : ∀ ρ : F, q (pp (decide (ρ ≠ 0)) + ρ • G2) = 0 := by decide +kernel
private theorem fz4 : q (0 + (1:F) • G2) = 0 := by decide +kernel

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
set_option maxHeartbeats 4000000 in
private theorem key : ∀ h1 : W4, q h1 = 0 → ∀ h2 : W4, q h2 = 0 → q (h1 + h2) = 0 →
    ∀ h3 : W4, q h3 = 0 → q (h1 + h3) = 0 → q (h2 + h3) = 0 →
    ∀ h4 : W4, q h4 = 0 → q (h1 + h4) = 0 → q (h2 + h4) = 0 → q (h3 + h4) = 0 →
    ∀ β : W4, q (β + h1) = 0 → q (β + h3) = 0 → q (β + h4) = 0 → q (β + (h2 + h3)) = 0 →
      (q (β + h2) = 0 → β = 0) ∧ (q (β + (h2 + h3 + h4)) = 0 → β = h2) := by
  decide +kernel

private theorem det_one_add {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι (ZMod 2)) :
    (1 + M).det = ∑ J : Finset ι,
      (M.submatrix (fun i : ↥J => i.val) (fun j : ↥J => j.val)).det := by
  have h := (Matrix.detRowAlternating (R := ZMod 2) (n := ι)).toMultilinearMap.map_add_univ M (1 : Matrix ι ι (ZMod 2))
  rw [add_comm]
  have h' : (M + 1).det = ∑ J : Finset ι, (Matrix.of (J.piecewise M (1 : Matrix ι ι (ZMod 2)))).det := h
  refine h'.trans (Finset.sum_congr rfl fun J _ => ?_)
  rw [Matrix.twoBlockTriangular_det _ (fun i => i ∈ J)]
  · have h1 : Matrix.toSquareBlockProp (Matrix.of (J.piecewise M (1 : Matrix ι ι (ZMod 2)))) (fun i => i ∈ J) =
        M.submatrix (fun i : ↥J => i.val) (fun j : ↥J => j.val) := by
      ext i j
      simp [Matrix.toSquareBlockProp, Matrix.toBlock, Finset.piecewise, i.2]
    have h2 : Matrix.toSquareBlockProp (Matrix.of (J.piecewise M (1 : Matrix ι ι (ZMod 2)))) (fun i => ¬ i ∈ J) = 1 := by
      ext i j
      simp [Matrix.toSquareBlockProp, Matrix.toBlock, Finset.piecewise, i.2, Matrix.one_apply,
        Subtype.ext_iff]
    rw [h1, h2, Matrix.det_one, mul_one]
    convert rfl
  · intro i hi j hj
    have hne : i ≠ j := fun e => hi (e ▸ hj)
    simp [Finset.piecewise, hi, hne]

private def restr {ι : Type} [DecidableEq ι] (H : Matrix ι ι (ZMod 2)) (R : Finset ι) :
    Matrix ι ι (ZMod 2) :=
  fun i j => if j ∈ R then H i j else 0

private theorem det_sub_restr {ι : Type} [DecidableEq ι] (H : Matrix ι ι (ZMod 2))
    (R J : Finset ι) :
    ((restr H R).submatrix (fun i : ↥J => i.val) (fun j : ↥J => j.val)).det =
      if J ⊆ R then (H.submatrix (fun i : ↥J => i.val) (fun j : ↥J => j.val)).det else 0 := by
  split_ifs with h
  · congr 1
    ext i j
    simp [restr, h j.2]
  · obtain ⟨j, hjJ, hjR⟩ := Finset.not_subset.mp h
    exact Matrix.det_eq_zero_of_column_eq_zero ⟨j, hjJ⟩ (fun i => by simp [restr, hjR])

private def minorSum {s : ℕ} (H : Matrix (Fin s × Fin 2) (Fin s × Fin 2) (ZMod 2))
    (U : Finset (Fin s)) : ZMod 2 :=
  ∑ J ∈ ((Finset.univ : Finset (Fin s × Fin 2)).powerset.filter
    (fun J => J.image Prod.fst = U)),
    Matrix.det (Matrix.submatrix H (fun i : ↥J => i.val) (fun j : ↥J => j.val))

private theorem minorSum_empty {s : ℕ} (H : Matrix (Fin s × Fin 2) (Fin s × Fin 2) (ZMod 2)) :
    minorSum H ∅ = 1 := by
  have hf : ((Finset.univ : Finset (Fin s × Fin 2)).powerset.filter
      (fun J => J.image Prod.fst = ∅)) = {∅} := by
    ext J
    simp [Finset.image_eq_empty]
  rw [minorSum, hf, Finset.sum_singleton]
  exact Matrix.det_isEmpty

private theorem compress {s : ℕ} (H : Matrix (Fin s × Fin 2) (Fin s × Fin 2) (ZMod 2))
    (U : Finset (Fin s)) :
    (1 + restr H (U ×ˢ (Finset.univ : Finset (Fin 2)))).det =
      ∑ U' ∈ U.powerset, minorSum H U' := by
  rw [det_one_add]
  simp only [det_sub_restr]
  rw [← Finset.sum_filter]
  have hmaps : ∀ J ∈ (Finset.univ : Finset (Finset (Fin s × Fin 2))).filter
      (fun J => J ⊆ U ×ˢ (Finset.univ : Finset (Fin 2))),
      J.image Prod.fst ∈ U.powerset := by
    intro J hJ
    rw [Finset.mem_powerset]
    intro a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    exact (Finset.mem_product.mp ((Finset.mem_filter.mp hJ).2 hx)).1
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun U' hU' => ?_
  rw [minorSum]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext J
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset,
    Finset.subset_univ]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    intro x hx
    rw [Finset.mem_product]
    refine ⟨Finset.mem_powerset.mp hU' ?_, Finset.mem_univ _⟩
    rw [← h]
    exact Finset.mem_image_of_mem _ hx

private def e2 : Fin 2 ≃ Fin 1 × Fin 2 where
  toFun := fun p => (0, p)
  invFun := fun i => i.2
  left_inv := fun _ => rfl
  right_inv := fun i => Prod.ext (Subsingleton.elim _ _) rfl

private theorem crit (H : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) F) :
    (∃ U : Finset (Fin 1), U.Nonempty ∧ minorSum H U ≠ 0) ↔
      q (H (0,0) (0,0), H (0,1) (0,1), H (0,0) (0,1), H (0,1) (0,0)) = 0 := by
  have hc := compress H (Finset.univ : Finset (Fin 1))
  have hr : restr H ((Finset.univ : Finset (Fin 1)) ×ˢ (Finset.univ : Finset (Fin 2))) = H := by
    ext i j
    exact if_pos (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
  have hp : (Finset.univ : Finset (Fin 1)).powerset = {∅, Finset.univ} := by decide
  rw [hr, hp, Finset.sum_pair (by decide), minorSum_empty] at hc
  have hdet : (1 + H).det = q (H (0,0) (0,0), H (0,1) (0,1), H (0,0) (0,1), H (0,1) (0,0)) := by
    rw [← Matrix.det_submatrix_equiv_self e2, Matrix.det_fin_two]
    have h2 : ∀ x y : F, x - y = x + y := by decide
    rw [h2]
    simp [e2, q]
  rw [← hdet, hc]
  constructor
  · rintro ⟨U, hU, hne⟩
    have hUu : U = Finset.univ := by
      obtain ⟨a, ha⟩ := hU
      ext b
      constructor
      · intro _
        exact Finset.mem_univ _
      · intro _
        rw [Subsingleton.elim b a]
        exact ha
    rw [hUu] at hne
    rcases zmod2_cases (minorSum H Finset.univ) with h | h
    · exact absurd h hne
    · rw [h]; decide
  · intro h
    refine ⟨Finset.univ, Finset.univ_nonempty, ?_⟩
    intro h0
    rw [h0] at h
    exact absurd h (by decide)

private theorem realize {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K]
    {N : Type} [AddCommGroup N] [Module F N] [Module.Finite F N]
    (ι : N →ₗ[F] K) (hι : Function.Injective ι)
    (hdim : 2 * finrank F N < finrank F K) (Ψ : N →ₗ[F] W4) :
    ∃ (t : K) (f0 f1 : K →ₗ[F] F), ∀ n,
      (f0 (ι n * 1), f1 (ι n * t), f0 (ι n * t), f1 (ι n * 1)) = Ψ n := by
  have : Finite K := Module.finite_of_finite F
  have : Finite N := Module.finite_of_finite F
  have hcard : Nat.card (N × N) < Nat.card K := by
    rw [Nat.card_prod, Module.natCard_eq_pow_finrank (K := F) (V := N),
      Module.natCard_eq_pow_finrank (K := F) (V := K), ← pow_add, Nat.card_zmod]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  obtain ⟨t, ht⟩ : ∃ t : K, ∀ x y : N, ι x * (ι y)⁻¹ ≠ t := by
    by_contra hcon
    push_neg at hcon
    have hsurj : Function.Surjective (fun p : N × N => ι p.1 * (ι p.2)⁻¹) := fun t => by
      obtain ⟨x, y, h⟩ := hcon t
      exact ⟨(x, y), h⟩
    exact absurd (Nat.card_le_card_of_surjective _ hsurj) (not_le.mpr hcard)
  let T : N × N →ₗ[F] K := ι.coprod ((LinearMap.mulRight F t) ∘ₗ ι)
  have hT : ∀ x y, T (x, y) = ι x + ι y * t := fun x y => by
    simp [T, LinearMap.coprod_apply]
  have hTker : LinearMap.ker T = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨x, y⟩ h
    rw [hT] at h
    by_cases hy : ι y = 0
    · rw [hy, zero_mul, add_zero] at h
      rw [hι (h.trans (map_zero ι).symm), hι (hy.trans (map_zero ι).symm)]
      rfl
    · exfalso
      apply ht (-x) y
      rw [map_neg, eq_comm]
      field_simp
      linear_combination h
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective T hTker
  have hg' : ∀ p, g (T p) = p := fun p => LinearMap.congr_fun hg p
  refine ⟨t, ((LinearMap.fst F F (F × F × F) ∘ₗ Ψ).coprod (LinearMap.fst F F F ∘ₗ
      LinearMap.snd F F (F × F) ∘ₗ LinearMap.snd F F (F × F × F) ∘ₗ Ψ)) ∘ₗ g,
    ((LinearMap.snd F F F ∘ₗ LinearMap.snd F F (F × F) ∘ₗ LinearMap.snd F F (F × F × F) ∘ₗ
      Ψ).coprod (LinearMap.fst F F (F × F) ∘ₗ LinearMap.snd F F (F × F × F) ∘ₗ Ψ)) ∘ₗ g, ?_⟩
  intro n
  have e1 : ι n * 1 = T (n, 0) := by rw [hT, map_zero, zero_mul, add_zero, mul_one]
  have e2 : ι n * t = T (0, n) := by rw [hT, map_zero, zero_add]
  rw [e1, e2]
  simp [hg', LinearMap.coprod_apply]

private theorem split_sum {r : ℕ} (y : Fin r → F) :
    ((0 : W4), y) = ∑ i, y i • ((0 : W4), (Pi.single i (1 : F) : Fin r → F)) := by
  refine Prod.ext ?_ ?_
  · simp [Prod.fst_sum]
  · rw [Prod.snd_sum]
    ext j
    simp [Finset.sum_apply, Pi.single_apply]

private theorem sound {r : ℕ} (Φ : W4 × (Fin r → F) →ₗ[F] W4) (a : Fin r → F)
    (h1 : ∀ m, q (Φ (z10 m, 0)) = 0)
    (h2 : ∀ m i, q (Φ (gc m, Pi.single i 1)) = 0)
    (h3 : ∀ i, q (Φ (pp (decide (a i ≠ 0)), Pi.single i 1)) = 0)
    (y : Fin r → F) (hy : q (Φ (0, y)) = 0) : ∑ i, a i * y i ≠ 0 := by
  let A : W4 →ₗ[F] W4 := Φ ∘ₗ LinearMap.inl F W4 (Fin r → F)
  have hA : ∀ x, Φ (x, 0) = A x := fun x => rfl
  have hsplit : ∀ (x : W4) (y : Fin r → F), Φ (x, y) = Φ (0, y) + A x := by
    intro x y
    rw [← hA, ← map_add]
    simp
  have b1 : q (A G1) = 0 := h1 0
  have b2 : q (A G2) = 0 := h1 1
  have b3 : q (A G3) = 0 := h1 2
  have b4 : q (A G4) = 0 := h1 3
  have b12 : q (A G1 + A G2) = 0 := by rw [← map_add]; exact h1 4
  have b13 : q (A G1 + A G3) = 0 := by rw [← map_add]; exact h1 5
  have b14 : q (A G1 + A G4) = 0 := by rw [← map_add]; exact h1 6
  have b23 : q (A G2 + A G3) = 0 := by rw [← map_add]; exact h1 7
  have b24 : q (A G2 + A G4) = 0 := by rw [← map_add]; exact h1 8
  have b34 : q (A G3 + A G4) = 0 := by rw [← map_add]; exact h1 9
  have hk := key _ b1 _ b2 b12 _ b3 b13 b23 _ b4 b14 b24 b34
  have hβ : ∀ i, Φ (0, Pi.single i 1) = a i • A G2 := by
    intro i
    have c1 : q (Φ (0, Pi.single i 1) + A G1) = 0 := by rw [← hsplit]; exact h2 0 i
    have c3 : q (Φ (0, Pi.single i 1) + A G3) = 0 := by rw [← hsplit]; exact h2 1 i
    have c4 : q (Φ (0, Pi.single i 1) + A G4) = 0 := by rw [← hsplit]; exact h2 2 i
    have c23 : q (Φ (0, Pi.single i 1) + (A G2 + A G3)) = 0 := by
      rw [← map_add, ← hsplit]; exact h2 3 i
    obtain ⟨k0, k1⟩ := hk _ c1 c3 c4 c23
    have hp := h3 i
    rw [hsplit] at hp
    rcases zmod2_cases (a i) with h | h
    · have hd : decide (a i ≠ 0) = false := by simp [h]
      rw [hd] at hp
      change q (Φ (0, Pi.single i 1) + A G2) = 0 at hp
      rw [k0 hp, h, zero_smul]
    · have hd : decide (a i ≠ 0) = true := by simp [h]
      rw [hd] at hp
      change q (Φ (0, Pi.single i 1) + A (G2 + G3 + G4)) = 0 at hp
      rw [map_add, map_add] at hp
      rw [k1 hp, h, one_smul]
  intro hdot
  have hΦ : Φ (0, y) = 0 := by
    rw [split_sum y, map_sum]
    simp only [map_smul, hβ, smul_smul]
    rw [← Finset.sum_smul]
    have : ∑ i, y i * a i = ∑ i, a i * y i := Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    rw [this, hdot, zero_smul]
  rw [hΦ] at hy
  exact q_zero hy

private def Qc {K : Type} [Field K] [Algebra F K] (u : Fin 1 × Fin 2 → K)
    (f : Fin 1 × Fin 2 → (K →ₗ[F] F)) (w : K) : Prop :=
  q (f (0,0) (w * u (0,0)), f (0,1) (w * u (0,1)), f (0,0) (w * u (0,1)), f (0,1) (w * u (0,0))) = 0

private def ptN {r : ℕ} : Fin 10 ⊕ (Fin 4 × Fin r) → W4 × (Fin r → F)
  | .inl m => (z10 m, 0)
  | .inr (m, i) => (gc m, Pi.single i 1)

private theorem single_ne {r : ℕ} (i : Fin r) : (Pi.single i 1 : Fin r → F) ≠ 0 := by
  intro h
  have := congrFun h i
  simp at this

private theorem single_inj {r : ℕ} {i i' : Fin r}
    (h : (Pi.single i 1 : Fin r → F) = Pi.single i' 1) : i = i' := by
  have := congrFun h i
  by_contra hne
  simp [Pi.single_apply, hne] at this

private theorem ptN_inj {r : ℕ} : Function.Injective (ptN (r := r)) := by
  rintro (m | ⟨m, i⟩) (m' | ⟨m', i'⟩) h <;> simp only [ptN, Prod.mk.injEq] at h
  · rw [z10_inj h.1]
  · exact absurd h.2.symm (single_ne i')
  · exact absurd h.2 (single_ne i)
  · rw [gc_inj h.1, single_inj h.2]

private theorem ptN_fst {r : ℕ} : ∀ idx, (ptN (r := r) idx).1 ≠ 0 := by
  rintro (m | ⟨m, i⟩)
  · exact z10_ne m
  · exact gc_ne m

private theorem ptN_pin {r : ℕ} : ∀ idx (i : Fin r) (b : Bool),
    ptN idx ≠ (pp b, Pi.single i 1) := by
  rintro (m | ⟨m, i'⟩) i b h <;> simp only [ptN, Prod.mk.injEq] at h
  · exact single_ne i h.2.symm
  · exact gc_pp m b h.1

private theorem core {K : Type} [Field K] [DecidableEq K] [Algebra F K] [FiniteDimensional F K]
    (odd : finrank F K % 2 = 1) (r : ℕ) (hk : 2 * (r + 4) ≤ finrank F K)
    (ι : (Fin r → F) →ₗ[F] K) (hι : Function.Injective ι) :
    ∃ (C : Finset K) (pin : Fin r × Bool → K),
      C.card = 10 + 4 * r ∧ (∀ z ∈ C, z ≠ 0 ∧ z⁻¹ ∉ LinearMap.range ι) ∧
      Function.Injective pin ∧
      (∀ p, pin p ≠ 0 ∧ pin p ∉ C ∧ (pin p)⁻¹ ∉ LinearMap.range ι) ∧
      ∀ Srv : Finset K → Prop,
        (∀ Y : Finset K, (0 : K) ∉ Y → (Srv Y ↔
          ∃ (u : Fin 1 × Fin 2 → K) (f : Fin 1 × Fin 2 → (K →ₗ[F] F)), ∀ z ∈ Y,
            ∃ U : Finset (Fin 1), U.Nonempty ∧ minorSum (fun i j => f i (z⁻¹ * u j)) U ≠ 0)) →
        ∀ (X : Finset (Fin r → F)), (0 : Fin r → F) ∉ X → ∀ (a : Fin r → F) (d : ℕ),
          ((∃ D : Finset K, D ⊆ X.image (fun x => (ι x)⁻¹) ∧ D.card ≤ d ∧
            Srv ((X.image (fun x => (ι x)⁻¹) \ D) ∪
              (C ∪ Finset.univ.image (fun i : Fin r => pin (i, decide (a i ≠ 0)))))) ↔
          (X.filter (fun x => ∑ i, a i * x i = 0)).card ≤ d) := by
  let M : Submodule F K := LinearMap.range ι
  obtain ⟨Cc, hC⟩ := Submodule.exists_isCompl M
  have hMC := Submodule.finrank_add_eq_of_isCompl hC
  have hM : finrank F M = r := by
    rw [LinearMap.finrank_range_of_inj hι, Module.finrank_fin_fun]
  have hV4 : finrank F W4 = 4 := by simp [Module.finrank_prod]
  obtain ⟨j, hj⟩ := finrank_le_iff_exists_linearMap.mp
    (show finrank F W4 ≤ finrank F Cc by omega)
  let J : W4 × (Fin r → F) →ₗ[F] K := (Cc.subtype ∘ₗ j).coprod ι
  have J_apply : ∀ x y, J (x, y) = (j x : K) + ι y := by
    intro x y
    simp [J, LinearMap.coprod_apply]
  have hjM : ∀ x, (j x : K) ∈ M → x = 0 := by
    intro x h1
    have h3 : (j x : K) ∈ M ⊓ Cc := Submodule.mem_inf.mpr ⟨h1, (j x).2⟩
    rw [hC.inf_eq_bot] at h3
    have h2 : (j x : K) = 0 := (Submodule.mem_bot F).mp h3
    exact hj (Subtype.ext (by rw [h2, map_zero]; rfl))
  have hJr : ∀ n, J n ∈ M → n.1 = 0 := by
    rintro ⟨x, y⟩ h
    rw [J_apply] at h
    apply hjM
    have e : (j x : K) = ((j x : K) + ι y) - ι y := by ring
    rw [e]
    exact M.sub_mem h (LinearMap.mem_range_self ι y)
  have hJ0 : ∀ n, J n = 0 → n = 0 := by
    rintro ⟨x, y⟩ h
    have hx : x = 0 := hJr (x, y) (by rw [h]; exact M.zero_mem)
    subst hx
    rw [J_apply, map_zero] at h
    have h' : ι y = 0 := by simpa using h
    have hy : y = 0 := hι (h'.trans (map_zero ι).symm)
    rw [hy]
    rfl
  have hJ : Function.Injective J := (injective_iff_map_eq_zero J).mpr hJ0
  have hJne : ∀ n : W4 × (Fin r → F), n.1 ≠ 0 → J n ≠ 0 :=
    fun n hn h => hn (by rw [hJ0 n h]; rfl)
  have hdim : 2 * finrank F (W4 × (Fin r → F)) < finrank F K := by
    have : finrank F (W4 × (Fin r → F)) = 4 + r := by
      rw [Module.finrank_prod, hV4, Module.finrank_fin_fun]
    omega
  have hιJ : ∀ y, ι y = J (0, y) := by
    intro y
    rw [J_apply]
    simp
  let pin : Fin r × Bool → K := fun p => (J (pp p.2, Pi.single p.1 1))⁻¹
  let C : Finset K := Finset.univ.image (fun idx => (J (ptN idx))⁻¹)
  have hCmem : ∀ z, z ∈ C ↔ ∃ idx, z = (J (ptN idx))⁻¹ := by
    intro z
    simp only [C, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨idx, h⟩ => ⟨idx, h.symm⟩, fun ⟨idx, h⟩ => ⟨idx, h.symm⟩⟩
  refine ⟨C, pin, ?_, ?_, ?_, ?_, ?_⟩
  · have hinj : Function.Injective (fun idx => (J (ptN (r := r) idx))⁻¹) := fun a b h =>
      ptN_inj (hJ (inv_injective h))
    rw [Finset.card_image_of_injective _ hinj]
    simp [Fintype.card_sum, Fintype.card_prod]
  · intro z hz
    obtain ⟨idx, rfl⟩ := (hCmem z).mp hz
    refine ⟨inv_ne_zero (hJne _ (ptN_fst idx)), ?_⟩
    rw [inv_inv]
    exact fun h => ptN_fst idx (hJr _ h)
  · intro p p' h
    have e := hJ (inv_injective h)
    exact Prod.ext (single_inj (congrArg Prod.snd e)) (pp_inj (congrArg Prod.fst e))
  · intro p
    refine ⟨inv_ne_zero (hJne _ (pp_ne _)), ?_, ?_⟩
    · intro hp
      obtain ⟨idx, h⟩ := (hCmem _).mp hp
      exact ptN_pin idx p.1 p.2 (hJ (inv_injective h)).symm
    · show (J (pp p.2, Pi.single p.1 1))⁻¹⁻¹ ∉ M
      rw [inv_inv]
      exact fun h => pp_ne _ (hJr _ h)
  intro Srv hS X hX0 a d
  have hSq : ∀ Y : Finset K, (0 : K) ∉ Y →
      (Srv Y ↔ ∃ (u : Fin 1 × Fin 2 → K) (f : Fin 1 × Fin 2 → (K →ₗ[F] F)),
        ∀ z ∈ Y, Qc u f z⁻¹) := by
    intro Y hY
    rw [hS Y hY]
    constructor
    · rintro ⟨u, f, h⟩
      exact ⟨u, f, fun z hz => (crit _).mp (h z hz)⟩
    · rintro ⟨u, f, h⟩
      exact ⟨u, f, fun z hz => (crit _).mpr (h z hz)⟩
  let pts : W4 × (Fin r → F) → Prop := fun n =>
    (∃ idx, n = ptN idx) ∨ ∃ i, n = (pp (decide (a i ≠ 0)), Pi.single i 1)
  let T : Finset K := C ∪ Finset.univ.image (fun i : Fin r => pin (i, decide (a i ≠ 0)))
  have hTmem : ∀ z, z ∈ T ↔ ∃ n, pts n ∧ z = (J n)⁻¹ := by
    intro z
    constructor
    · intro hz
      rcases Finset.mem_union.mp hz with h | h
      · obtain ⟨idx, rfl⟩ := (hCmem z).mp h
        exact ⟨_, Or.inl ⟨idx, rfl⟩, rfl⟩
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h
        exact ⟨_, Or.inr ⟨i, rfl⟩, rfl⟩
    · rintro ⟨n, (⟨idx, rfl⟩ | ⟨i, rfl⟩), rfl⟩
      · exact Finset.mem_union_left _ ((hCmem _).mpr ⟨idx, rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  have hpts : ∀ n, pts n → n.1 ≠ 0 := by
    rintro n (⟨idx, rfl⟩ | ⟨i, rfl⟩)
    · exact ptN_fst idx
    · exact pp_ne _
  let Z : Finset K := X.image (fun x => (ι x)⁻¹)
  have hZT0 : ∀ D : Finset K, (0 : K) ∉ (Z \ D) ∪ T := by
    intro D h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨x, hx, hx0⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp h).1
      have h1 : ι x = 0 := inv_eq_zero.mp hx0
      have h2 : x = 0 := hι (h1.trans (map_zero ι).symm)
      exact hX0 (h2 ▸ hx)
    · obtain ⟨n, hn, h0⟩ := (hTmem 0).mp h
      exact hJne n (hpts n hn) (inv_eq_zero.mp h0.symm)
  have hcomp : ∃ (u : Fin 1 × Fin 2 → K) (f : Fin 1 × Fin 2 → (K →ₗ[F] F)),
      (∀ n, pts n → Qc u f (J n)) ∧
        (∀ y : Fin r → F, ∑ i, a i * y i ≠ 0 → Qc u f (J (0, y))) := by
    let ρf : (Fin r → F) →ₗ[F] F := ∑ i, a i • LinearMap.proj i
    have hρ : ∀ y, ρf y = ∑ i, a i * y i := by
      intro y
      simp [ρf]
    let Ψ : W4 × (Fin r → F) →ₗ[F] W4 :=
      LinearMap.id.coprod ((LinearMap.toSpanSingleton F W4 G2) ∘ₗ ρf)
    have hΨ : ∀ x y, Ψ (x, y) = x + (∑ i, a i * y i) • G2 := by
      intro x y
      simp [Ψ, LinearMap.coprod_apply, hρ, Finset.sum_smul]
    obtain ⟨t, f0, f1, hreal⟩ := realize J hJ hdim Ψ
    refine ⟨fun p => if p.2 = 0 then 1 else t, fun p => if p.2 = 0 then f0 else f1, ?_, ?_⟩
    · intro n hn
      show q (f0 (J n * 1), f1 (J n * t), f0 (J n * t), f1 (J n * 1)) = 0
      rw [hreal n]
      rcases hn with ⟨idx, rfl⟩ | ⟨i, rfl⟩
      · rcases idx with m | ⟨m, i⟩
        · show q (Ψ (z10 m, 0)) = 0
          rw [hΨ]
          have e : ∑ i, a i * (0 : Fin r → F) i = 0 := by simp
          rw [e]
          exact fz1 m
        · show q (Ψ (gc m, Pi.single i 1)) = 0
          rw [hΨ]
          exact fz2 m _
      · rw [hΨ]
        have e : ∑ j, a j * (Pi.single i (1 : F) : Fin r → F) j = a i := by
          simp [Pi.single_apply]
        rw [e]
        exact fz3 (a i)
    · intro y hy
      show q (f0 (J (0, y) * 1), f1 (J (0, y) * t), f0 (J (0, y) * t), f1 (J (0, y) * 1)) = 0
      rw [hreal, hΨ, (zmod2_cases _).resolve_left hy]
      exact fz4
  have hsound : ∀ (u : Fin 1 × Fin 2 → K) (f : Fin 1 × Fin 2 → (K →ₗ[F] F)),
      (∀ n, pts n → Qc u f (J n)) → ∀ y : Fin r → F, Qc u f (J (0, y)) →
        ∑ i, a i * y i ≠ 0 := by
    intro u f hp y hy
    let φ : K →ₗ[F] W4 := ((f (0,0)) ∘ₗ LinearMap.mulRight F (u (0,0))).prod
      (((f (0,1)) ∘ₗ LinearMap.mulRight F (u (0,1))).prod
        (((f (0,0)) ∘ₗ LinearMap.mulRight F (u (0,1))).prod
          ((f (0,1)) ∘ₗ LinearMap.mulRight F (u (0,0)))))
    exact sound (φ ∘ₗ J) a (fun m => hp _ (Or.inl ⟨Sum.inl m, rfl⟩))
      (fun m i => hp _ (Or.inl ⟨Sum.inr (m, i), rfl⟩)) (fun i => hp _ (Or.inr ⟨i, rfl⟩)) y hy
  constructor
  · rintro ⟨D, -, hDd, hsrv⟩
    obtain ⟨u, f, h⟩ := (hSq _ (hZT0 D)).mp hsrv
    have hp : ∀ n, pts n → Qc u f (J n) := by
      intro n hn
      have := h _ (Finset.mem_union_right _ ((hTmem _).mpr ⟨n, hn, rfl⟩))
      rwa [inv_inv] at this
    refine le_trans (Finset.card_le_card_of_injOn (fun x => (ι x)⁻¹) ?_ ?_) hDd
    · intro x hx
      have hx' := Finset.mem_filter.mp hx
      by_contra hn
      have hz : (ι x)⁻¹ ∈ (Z \ D) ∪ T :=
        Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ hx'.1, hn⟩)
      have := h _ hz
      rw [inv_inv, hιJ] at this
      exact hsound u f hp x this hx'.2
    · intro x _ y _ hxy
      exact hι (inv_injective hxy)
  · intro hle
    obtain ⟨u, f, hp, hq⟩ := hcomp
    refine ⟨(X.filter (fun x => ∑ i, a i * x i = 0)).image (fun x => (ι x)⁻¹),
      Finset.image_subset_image (Finset.filter_subset _ _),
      le_trans Finset.card_image_le hle, ?_⟩
    refine (hSq _ (hZT0 _)).mpr ⟨u, f, fun z hz => ?_⟩
    rcases Finset.mem_union.mp hz with h | h
    · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp h
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h1
      rw [inv_inv, hιJ]
      refine hq x (fun h0 => h2 ?_)
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx, h0⟩)
    · obtain ⟨n, hn, rfl⟩ := (hTmem z).mp h
      rw [inv_inv]
      exact hp n hn

private def dotV {r : ℕ} (a x : Fin r → F) : F := ∑ i, a i * x i

private def priceV {r : ℕ} (X : Finset (Fin r → F)) (a : Fin r → F) : ℕ :=
  (X.filter (fun x => dotV a x = 0)).card

private def ax {r : ℕ} (i : Fin r) : Fin r → F := fun j => if j = i then (1 : F) else 0

private theorem dot_ax {r : ℕ} (j : Fin r) (x : Fin r → F) : dotV (ax j) x = x j := by
  simp [dotV, ax]

private theorem dot_ax2 {r : ℕ} (j j' : Fin r) (x : Fin r → F) :
    dotV (ax j + ax j') x = x j + x j' := by
  simp [dotV, ax, add_mul, Finset.sum_add_distrib]

private theorem cnt1 : ∀ l : Fin 3,
    (Finset.univ.filter (fun c : Fin 3 => (if l = c then (0 : F) else 1) = 0)).card = 1 := by
  decide +kernel

private theorem cnt2 : ∀ l l' : Fin 3,
    ((Finset.univ.filter (fun c : Fin 3 =>
      (if l = c then (0 : F) else 1) + (if l' = c then (0 : F) else 1) = 0)).card = 1 ↔ l ≠ l') := by
  decide +kernel

private theorem price_img {r : ℕ} (w : Fin 3 → (Fin r → F)) (hw : Function.Injective w)
    (a : Fin r → F) :
    priceV (Finset.univ.image w) a = (Finset.univ.filter (fun c => dotV a (w c) = 0)).card := by
  unfold priceV
  rw [Finset.filter_image, Finset.card_image_of_injective _ hw]

private theorem lt1 {r : ℕ} (w : Fin 3 → (Fin r → F)) (hw : Function.Injective w)
    (l : Fin r → Fin 3) (hl : ∀ c j, w c j = if l j = c then 0 else 1) (j : Fin r) :
    priceV (Finset.univ.image w) (ax j) = 1 := by
  rw [price_img w hw]
  have e : Finset.univ.filter (fun c => dotV (ax j) (w c) = 0) =
      Finset.univ.filter (fun c : Fin 3 => (if l j = c then (0 : F) else 1) = 0) := by
    refine Finset.filter_congr (fun c _ => ?_)
    rw [dot_ax, hl]
  rw [e]
  exact cnt1 (l j)

private theorem lt2 {r : ℕ} (w : Fin 3 → (Fin r → F)) (hw : Function.Injective w)
    (l : Fin r → Fin 3) (hl : ∀ c j, w c j = if l j = c then 0 else 1) (j j' : Fin r) :
    priceV (Finset.univ.image w) (ax j + ax j') = 1 ↔ l j ≠ l j' := by
  rw [price_img w hw]
  have e : Finset.univ.filter (fun c => dotV (ax j + ax j') (w c) = 0) =
      Finset.univ.filter (fun c : Fin 3 =>
        (if l j = c then (0 : F) else 1) + (if l j' = c then (0 : F) else 1) = 0) := by
    refine Finset.filter_congr (fun c _ => ?_)
    rw [dot_ax2, hl, hl]
  rw [e]
  exact cnt2 (l j) (l j')

private theorem other : ∀ c : Fin 3, ∃ c' : Fin 3, c' ≠ c := by decide

private theorem color (r n : ℕ) (dims : Fin n ⊕ Fin 3 ≃ Fin r)
    (H : SimpleGraph (Fin n)) (allowed : Fin n → Finset (Fin 3)) :
    Nonempty ({X : Finset (Fin r → F) // ((0 : Fin r → F) ∉ X ∧ X.card = 3) ∧
        (∀ i : Fin r, priceV X (ax i) = 1) ∧
        (∀ c c' : Fin 3, c ≠ c' → priceV X (ax (dims (Sum.inr c)) + ax (dims (Sum.inr c'))) = 1) ∧
        (∀ i j : Fin n, H.Adj i j → priceV X (ax (dims (Sum.inl i)) + ax (dims (Sum.inl j))) = 1) ∧
        ∀ (i : Fin n) (c : Fin 3), c ∉ allowed i →
          priceV X (ax (dims (Sum.inl i)) + ax (dims (Sum.inr c))) = 1} ≃
      {f : Fin n → Fin 3 // (∀ i, f i ∈ allowed i) ∧ ∀ i j, H.Adj i j → f i ≠ f j}) := by
  let lab : (Fin n → Fin 3) → Fin n ⊕ Fin 3 → Fin 3 := fun f => Sum.elim f id
  let pt : (Fin n → Fin 3) → Fin 3 → Fin r → F := fun f c j =>
    if lab f (dims.symm j) = c then 0 else 1
  have hpt : ∀ f c j, pt f c j = if (fun j => lab f (dims.symm j)) j = c then 0 else 1 :=
    fun _ _ _ => rfl
  have hpt_inr : ∀ f c c', pt f c (dims (Sum.inr c')) = if c' = c then 0 else 1 := by
    intro f c c'
    simp [pt, lab]
  have hpt_inl : ∀ f c i, pt f c (dims (Sum.inl i)) = if f i = c then 0 else 1 := by
    intro f c i
    simp [pt, lab]
  have hpt_inj : ∀ f, Function.Injective (pt f) := by
    intro f c c' h
    have := congrFun h (dims (Sum.inr c))
    rw [hpt_inr, hpt_inr] at this
    by_contra hne
    simp [hne] at this
  have hlab_inl : ∀ f i, lab f (dims.symm (dims (Sum.inl i))) = f i := by
    intro f i
    simp [lab]
  have hlab_inr : ∀ f c, lab f (dims.symm (dims (Sum.inr c))) = c := by
    intro f c
    simp [lab]
  let Ps : (Fin n → Fin 3) → Finset (Fin r → F) := fun f => Finset.univ.image (pt f)
  have hfit : ∀ f : Fin n → Fin 3, ((∀ i, f i ∈ allowed i) ∧ ∀ i j, H.Adj i j → f i ≠ f j) →
      ((0 : Fin r → F) ∉ Ps f ∧ (Ps f).card = 3) ∧
        (∀ i : Fin r, priceV (Ps f) (ax i) = 1) ∧
        (∀ c c' : Fin 3, c ≠ c' →
          priceV (Ps f) (ax (dims (Sum.inr c)) + ax (dims (Sum.inr c'))) = 1) ∧
        (∀ i j : Fin n, H.Adj i j →
          priceV (Ps f) (ax (dims (Sum.inl i)) + ax (dims (Sum.inl j))) = 1) ∧
        ∀ (i : Fin n) (c : Fin 3), c ∉ allowed i →
          priceV (Ps f) (ax (dims (Sum.inl i)) + ax (dims (Sum.inr c))) = 1 := by
    intro f hf
    refine ⟨⟨?_, ?_⟩, fun i => lt1 (pt f) (hpt_inj f) _ (hpt f) i, ?_, ?_, ?_⟩
    · intro h0
      obtain ⟨c, -, hc⟩ := Finset.mem_image.mp h0
      obtain ⟨c', hc'⟩ := other c
      have := congrFun hc (dims (Sum.inr c'))
      rw [hpt_inr, if_neg hc'] at this
      exact one_ne_zero this
    · rw [Finset.card_image_of_injective _ (hpt_inj f)]
      rfl
    · intro c c' hcc
      rw [lt2 (pt f) (hpt_inj f) _ (hpt f), hlab_inr, hlab_inr]
      exact hcc
    · intro i j hij
      rw [lt2 (pt f) (hpt_inj f) _ (hpt f), hlab_inl, hlab_inl]
      exact hf.2 i j hij
    · intro i c hc
      rw [lt2 (pt f) (hpt_inj f) _ (hpt f), hlab_inl, hlab_inr]
      intro he
      exact hc (he ▸ hf.1 i)
  let Φ : {f : Fin n → Fin 3 // (∀ i, f i ∈ allowed i) ∧ ∀ i j, H.Adj i j → f i ≠ f j} →
      {X : Finset (Fin r → F) // ((0 : Fin r → F) ∉ X ∧ X.card = 3) ∧
        (∀ i : Fin r, priceV X (ax i) = 1) ∧
        (∀ c c' : Fin 3, c ≠ c' → priceV X (ax (dims (Sum.inr c)) + ax (dims (Sum.inr c'))) = 1) ∧
        (∀ i j : Fin n, H.Adj i j → priceV X (ax (dims (Sum.inl i)) + ax (dims (Sum.inl j))) = 1) ∧
        ∀ (i : Fin n) (c : Fin 3), c ∉ allowed i →
          priceV X (ax (dims (Sum.inl i)) + ax (dims (Sum.inr c))) = 1} :=
    fun f => ⟨Ps f.1, hfit f.1 f.2⟩
  have hinj : Function.Injective Φ := by
    rintro ⟨f, hf⟩ ⟨f', hf'⟩ h
    have hP : Ps f = Ps f' := congrArg Subtype.val h
    have hc : ∀ c, pt f c = pt f' c := by
      intro c
      have hm : pt f c ∈ Ps f' := hP ▸ Finset.mem_image_of_mem _ (Finset.mem_univ c)
      obtain ⟨c'', -, hc''⟩ := Finset.mem_image.mp hm
      have := congrFun hc'' (dims (Sum.inr c))
      rw [hpt_inr, hpt_inr, if_pos rfl] at this
      by_cases he : c = c''
      · rw [← he] at hc''
        exact hc''.symm
      · rw [if_neg he] at this
        exact absurd this one_ne_zero
    apply Subtype.ext
    funext i
    have := congrFun (hc (f i)) (dims (Sum.inl i))
    rw [hpt_inl, hpt_inl, if_pos rfl] at this
    by_contra hne
    rw [if_neg (Ne.symm hne)] at this
    exact zero_ne_one this
  have hsurj : Function.Surjective Φ := by
    rintro ⟨X, ⟨hX0, hX3⟩, hax, hpal, hedge, hforb⟩
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hX3
    let w0 : Fin 3 → Fin r → F := ![x, y, z]
    have hw0 : Function.Injective w0 := by
      intro c c' h
      fin_cases c <;> fin_cases c' <;> simp_all [w0]
    have hXw : ({x, y, z} : Finset (Fin r → F)) = Finset.univ.image w0 := by
      ext t
      simp [w0, Fin.exists_fin_succ]
      tauto
    rw [hXw] at hax hpal hedge hforb
    have hex : ∀ j, ∃ l : Fin 3, ∀ c, w0 c j = if l = c then 0 else 1 := by
      intro j
      have h1 := hax j
      rw [price_img w0 hw0] at h1
      obtain ⟨l, hl⟩ := Finset.card_eq_one.mp h1
      refine ⟨l, fun c => ?_⟩
      have hmem : c ∈ Finset.univ.filter (fun c => dotV (ax j) (w0 c) = 0) ↔ c = l := by
        rw [hl, Finset.mem_singleton]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, dot_ax] at hmem
      by_cases hc : l = c
      · rw [if_pos hc]
        exact hmem.mpr hc.symm
      · rw [if_neg hc]
        rcases zmod2_cases (w0 c j) with h0 | h0
        · exact absurd (hmem.mp h0).symm hc
        · exact h0
    choose l0 hl0 using hex
    let π : Fin 3 → Fin 3 := fun c => l0 (dims (Sum.inr c))
    have hπ : Function.Injective π := by
      intro c c' h
      by_contra hne
      exact ((lt2 w0 hw0 l0 (fun c j => hl0 j c) _ _).mp (hpal c c' hne)) h
    let e : Fin 3 ≃ Fin 3 := Equiv.ofBijective π (Finite.injective_iff_bijective.mp hπ)
    have he : ∀ c, e c = l0 (dims (Sum.inr c)) := fun c => rfl
    let f : Fin n → Fin 3 := fun i => e.symm (l0 (dims (Sum.inl i)))
    have hlab : ∀ j, lab f (dims.symm j) = e.symm (l0 j) := by
      intro j
      obtain ⟨s, rfl⟩ := dims.surjective j
      rw [Equiv.symm_apply_apply]
      rcases s with i | c
      · rfl
      · show c = e.symm (l0 (dims (Sum.inr c)))
        rw [← he, Equiv.symm_apply_apply]
    have hptw : pt f = w0 ∘ e := by
      funext c j
      show (if lab f (dims.symm j) = c then (0 : F) else 1) = w0 (e c) j
      rw [hl0, hlab]
      by_cases h1 : l0 j = e c
      · rw [if_pos h1, if_pos (by rw [h1, Equiv.symm_apply_apply])]
      · rw [if_neg h1, if_neg (fun h2 => h1 (by rw [← h2, Equiv.apply_symm_apply]))]
    have hPs : Ps f = Finset.univ.image w0 := by
      show Finset.univ.image (pt f) = Finset.univ.image w0
      rw [hptw, ← Finset.image_image, Finset.image_univ_equiv]
    have hfe : ∀ i, l0 (dims (Sum.inl i)) = e (f i) := by
      intro i
      show l0 (dims (Sum.inl i)) = e (e.symm (l0 (dims (Sum.inl i))))
      rw [Equiv.apply_symm_apply]
    have hprop : (∀ i, f i ∈ allowed i) ∧ ∀ i j, H.Adj i j → f i ≠ f j := by
      constructor
      · intro i
        by_contra hc
        have h1 := (lt2 w0 hw0 l0 (fun c j => hl0 j c) _ _).mp (hforb i (f i) hc)
        exact h1 (by rw [hfe, he])
      · intro i j hij hfij
        have h1 := (lt2 w0 hw0 l0 (fun c j => hl0 j c) _ _).mp (hedge i j hij)
        exact h1 (by rw [hfe, hfe, hfij])
    refine ⟨⟨f, hprop⟩, ?_⟩
    apply Subtype.ext
    show Ps f = ({x, y, z} : Finset (Fin r → F))
    rw [hPs, hXw]
  exact ⟨(Equiv.ofBijective Φ ⟨hinj, hsurj⟩).symm⟩

end PEqualNP.Outside.L_meta_60488

theorem PEqualNP.Outside.L_meta_60488 : (
let nonlinear := fun (g : PEqualNP.CircuitLowerBounds.Gate) =>
  (g.inputs.length == 2) &&
  xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
      (xor (g.op.eval [true, false]) (g.op.eval [true, true]))
let depths := fun (width : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
  C.gates.foldl (fun (ds : List ℕ) g =>
    ds ++ [(g.inputs.map (fun a => ds.getD a 0)).foldr max 0 + (nonlinear g).toNat])
    (List.replicate width 0)
let fits := fun (n m q : ℕ) (G : Fin q → Fin n → Fin m → Bool) (t : ℕ) =>
  ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin q → ℕ),
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+m) C ∧
    (∀ g ∈ C.gates, g.inputs.length ≤ 2) ∧ C.gates.countP nonlinear ≤ t ∧
    ∀ j : Fin q, (depths (n+m) C).getD (tap j) 0 ≤ 1 ∧
      PEqualNP.Represents.Represents (G j) ⟨C.gates, tap j⟩

let F := ZMod 2
∀ (K : Type) [Field K] [DecidableEq K] [Algebra F K] [FiniteDimensional F K],
  let k := Module.finrank F K
  let serves := fun (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F) (Y : Finset K) =>
    let n := k+1
    let point : Fin n → K := Fin.cases 0 basis
    let mult := fun (z : K) (x y : Fin n) => decide (bit (z * point x * point y) ≠ 0)
    let residual := fun {g : ℕ} (T : Fin g → Fin n → Fin n → Bool) (S : Finset (Fin g))
        (z : K) (x y : Fin n) => xor (mult z x y) (((S.filter (fun i => T i x y)).card % 2) == 1)
    ∃ (p : ℕ) (T : Fin p → Fin n → Fin n → Bool),
      fits n n p T 1 ∧ ∀ z ∈ Y, ∃ S : Finset (Fin p),
        fits n n 1 (fun _ => residual T S z) (k/2)
  k % 2 = 1 → ∀ r : ℕ, 2 ≤ r → 2*(r+4) ≤ k →
    let V := Fin r → F
    ∀ ι : V →ₗ[F] K, Function.Injective ι →
      ∃ (C : Finset K) (pin : Fin r × Bool → K),
        C.card = 10+4*r ∧ (∀ z ∈ C, z ≠ 0 ∧ z⁻¹ ∉ ι.range) ∧
        Function.Injective pin ∧ (∀ p, pin p ≠ 0 ∧ pin p ∉ C ∧ (pin p)⁻¹ ∉ ι.range) ∧
        ∀ (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F), bit ≠ 0 →
          let ask := fun (X : Finset V) (a : V) (d : ℕ) =>
            let Z := X.image (fun x => (ι x)⁻¹)
            let T := C ∪ Finset.univ.image (fun i : Fin r => pin (i, decide (a i ≠ 0)))
            ∃ D : Finset K, D ⊆ Z ∧ D.card ≤ d ∧ serves basis bit ((Z \ D) ∪ T)
          let dot := fun (a x : V) => ∑ i, a i * x i
          let price := fun (X : Finset V) (a : V) => (X.filter (fun x => dot a x = 0)).card
          let triple := fun (X : Finset V) => (0 : V) ∉ X ∧ X.card = 3
          (∀ (X : Finset V), triple X → ∀ (a : V) (d : ℕ), (ask X a d ↔ price X a ≤ d)) ∧
            ∀ (n : ℕ) (dims : Fin n ⊕ Fin 3 ≃ Fin r)
                (H : SimpleGraph (Fin n)) (allowed : Fin n → Finset (Fin 3)),
              let axis := fun (i : Fin r) (j : Fin r) => if j = i then (1 : F) else 0
              let v := fun (i : Fin n) => axis (dims (Sum.inl i))
              let p := fun (c : Fin 3) => axis (dims (Sum.inr c))
              let fitsObs := fun (X : Finset V) =>
                triple X ∧ (∀ i : Fin r, price X (axis i) = 1) ∧
                (∀ c c' : Fin 3, c ≠ c' → price X (p c + p c') = 1) ∧
                (∀ i j : Fin n, H.Adj i j → price X (v i + v j) = 1) ∧
                ∀ (i : Fin n) (c : Fin 3), c ∉ allowed i → price X (v i + p c) = 1
              let proper := fun (f : Fin n → Fin 3) =>
                (∀ i, f i ∈ allowed i) ∧ ∀ i j, H.Adj i j → f i ≠ f j
              Nonempty ({X : Finset V // fitsObs X} ≃ {f : Fin n → Fin 3 // proper f})
) := by
  intro nonlinear depths fits F K _ _ _ _ k serves odd r hr hk V ι hι
  obtain ⟨C, pin, hC, hCz, hpin, hpinp, h⟩ := PEqualNP.Outside.L_meta_60488.core odd r hk ι hι
  refine ⟨C, pin, hC, hCz, hpin, hpinp, ?_⟩
  intro basis bit hbit ask dot price triple
  refine ⟨?_, ?_⟩
  · intro X hX a d
    exact h (serves basis bit)
      (fun Y hY => PEqualNP.Outside.L_meta_29768 K k basis bit hbit odd 1 Y hY) X hX.1 a d
  · intro n dims H allowed
    exact PEqualNP.Outside.L_meta_60488.color r n dims H allowed

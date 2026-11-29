import Mathlib
import PEqualNP.Defs
import PEqualNP.Outside.L_meta_29768

namespace PEqualNP.Outside.L_meta_60454

open Module

private abbrev F := ZMod 2
private abbrev V := F × F × F × F

private def q (v : V) : F := (1 + v.1) * (1 + v.2.1) + v.2.2.1 * v.2.2.2

-- The determinant criterion and realization below are adapted from
-- 7e2e961809020ba7a519a7234452b1f8056794f0 at lean/PEqualNP/Outside/L_meta_59377.lean.
private theorem q_zero : q 0 ≠ 0 := by decide +kernel
private theorem vv (v : V) : v + v = 0 := by revert v; decide +kernel
private theorem zmod2_cases (t : F) : t = 0 ∨ t = 1 := by revert t; decide +kernel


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
    (hdim : 2 * finrank F N < finrank F K) (Ψ : N →ₗ[F] V) :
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


private def base1 : V := (1,1,0,1)
private def base2 : V := (1,1,1,0)
private def base3 : V := (0,1,0,0)
private def base4 : V := (1,0,0,0)

private def anchors : Fin 10 → V :=
  ![base1, base2, base3, base4, base1+base2, base1+base3, base1+base4,
    base2+base3, base2+base4, base3+base4]

private def cuts : Fin 4 → V := ![(1,0,0,0), (0,1,0,0), (1,1,1,0), (1,0,0,1)]
private def pinVec (b : Bool) : V := if b then (0,0,0,1) else (1,1,0,0)

private theorem anchor_mem : ∀ m, q (anchors m) = 0 := by decide +kernel
private theorem anchor_ne : ∀ m, anchors m ≠ 0 := by decide +kernel
private theorem anchor_inj : Function.Injective anchors := by decide +kernel
private theorem cut_ne : ∀ m, cuts m ≠ 0 := by decide +kernel
private theorem cut_inj : Function.Injective cuts := by decide +kernel
private theorem pin_ne : ∀ b, pinVec b ≠ 0 := by decide +kernel
private theorem pin_inj : Function.Injective pinVec := by decide +kernel
private theorem cut_not_pin : ∀ m b, cuts m ≠ pinVec b := by decide +kernel

private theorem cut_eval : ∀ (b : F) m, q (cuts m + b • base1) = 0 := by decide +kernel
private theorem pin_eval : ∀ (b : F), q (pinVec (decide (b ≠ 0)) + b • base1) = 0 := by decide +kernel
private theorem coord_force : ∀ (v : V) (b : F),
    (∀ m, q (cuts m + v) = 0) → q (pinVec (decide (b ≠ 0)) + v) = 0 → v = b • base1 := by
  decide +kernel
private theorem query_eval : ∀ b : F, q (b • base1) = 0 ↔ b ≠ 0 := by decide +kernel

private def encode (g1 g2 g3 g4 v : V) : V :=
  v.1 • g4 + v.2.1 • g3 + v.2.2.1 • (g2 + g3 + g4) + v.2.2.2 • (g1 + g3 + g4)

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem encode_cert : ∀ g1 : V, q g1 = 0 → ∀ g2 : V, q g2 = 0 → q (g1+g2) = 0 →
    ∀ g3 : V, q g3 = 0 → q (g1+g3) = 0 → q (g2+g3) = 0 →
    ∀ g4 : V, q g4 = 0 → q (g1+g4) = 0 → q (g2+g4) = 0 → q (g3+g4) = 0 →
    (∀ w, ∃ v, encode g1 g2 g3 g4 v = w) ∧ (∀ v, q (encode g1 g2 g3 g4 v) = q v) := by
  decide +kernel

private theorem encode_same : ∀ v, encode base1 base2 base3 base4 v = v := by decide +kernel
private theorem encode_add (g1 g2 g3 g4 v w : V) :
    encode g1 g2 g3 g4 (v+w) = encode g1 g2 g3 g4 v + encode g1 g2 g3 g4 w := by
  simp only [encode, Prod.fst_add, Prod.snd_add, add_smul]
  abel
private theorem encode_smul (g1 g2 g3 g4 v : V) (a : F) :
    encode g1 g2 g3 g4 (a • v) = a • encode g1 g2 g3 g4 v := by
  rcases zmod2_cases a with h | h <;> simp [h, encode]

private theorem encode_apply {N : Type} [AddCommGroup N] [Module F N]
    (φ : V →ₗ[F] N) (v : V) :
    φ v = v.1 • φ base4 + v.2.1 • φ base3 + v.2.2.1 • (φ base2 + φ base3 + φ base4) +
      v.2.2.2 • (φ base1 + φ base3 + φ base4) := by
  have h := congrArg φ (encode_same v)
  simp only [encode, map_add, map_smul] at h
  exact h.symm

private def onBase {r : ℕ} : V →ₗ[F] (V × (Fin r → F)) := LinearMap.inl F V _
private def onData {r : ℕ} : (Fin r → F) →ₗ[F] (V × (Fin r → F)) := LinearMap.inr F V _

private theorem onData_eval {r : ℕ} (φ : (V × (Fin r → F)) →ₗ[F] V)
    (a x : Fin r → F) (h : ∀ i : Fin r, φ (0, Pi.single i 1) = a i • φ (base1, 0)) :
    φ (0, x) = dotProduct a x • φ (base1, 0) := by
  classical
  have hx : (∑ i : Fin r, x i • (Pi.single i 1 : Fin r → F)) = x := by
    simpa only [Pi.basisFun_repr, Pi.basisFun_apply] using (Pi.basisFun F (Fin r)).sum_repr x
  have hm := congrArg (φ.comp onData) hx
  change _ = φ (0, x) at hm
  rw [← hm, map_sum]
  simp only [map_smul, LinearMap.comp_apply]
  change (∑ i : Fin r, x i • φ (0, Pi.single i 1)) = _
  simp only [h, smul_smul, dotProduct, mul_comm (x _) (a _), Finset.sum_smul]

private theorem gadgetMap {r : ℕ} (φ : (V × (Fin r → F)) →ₗ[F] V)
    (a : Fin r → F) (hA : ∀ m, q (φ (anchors m, 0)) = 0)
    (hC : ∀ i m, q (φ (cuts m, Pi.single i 1)) = 0)
    (hP : ∀ i, q (φ (pinVec (decide (a i ≠ 0)), Pi.single i 1)) = 0) :
    ∀ x : Fin r → F, q (φ (0,x)) = 0 ↔ dotProduct a x ≠ 0 := by
  let E := encode (φ (base1,0)) (φ (base2,0)) (φ (base3,0)) (φ (base4,0))
  have hE (v) : φ (v,0) = E v := by
    exact encode_apply (φ.comp onBase) v
  have hadd (v w : V) : φ (v+w, 0) = φ (v,0) + φ (w,0) := map_add (φ.comp onBase) v w
  have h01 : q (φ (base1,0) + φ (base2,0)) = 0 := by rw [← hadd]; exact hA 4
  have h02 : q (φ (base1,0) + φ (base3,0)) = 0 := by rw [← hadd]; exact hA 5
  have h03 : q (φ (base1,0) + φ (base4,0)) = 0 := by rw [← hadd]; exact hA 6
  have h12 : q (φ (base2,0) + φ (base3,0)) = 0 := by rw [← hadd]; exact hA 7
  have h13 : q (φ (base2,0) + φ (base4,0)) = 0 := by rw [← hadd]; exact hA 8
  have h23 : q (φ (base3,0) + φ (base4,0)) = 0 := by rw [← hadd]; exact hA 9
  obtain ⟨hsurj, hq⟩ := encode_cert _ (hA 0) _ (hA 1) h01 _ (hA 2) h02 h12 _ (hA 3) h03 h13 h23
  change Function.Surjective E at hsurj
  change ∀ v, q (E v) = q v at hq
  have hi (i : Fin r) : φ (0, Pi.single i 1) = a i • φ (base1,0) := by
    obtain ⟨v, hv⟩ := hsurj (φ (0, Pi.single i 1))
    have hsplit (c : V) : φ (c, Pi.single i 1) = E (c + v) := by
      rw [show ((c, Pi.single i 1) : V × (Fin r → F)) = (c,0) + (0, Pi.single i 1) by simp,
        map_add, hE, ← hv]
      exact (encode_add _ _ _ _ _ _).symm
    have hforce := coord_force v (a i)
      (fun m => by rw [← hq (cuts m + v), ← hsplit]; exact hC i m)
      (by rw [← hq (pinVec (decide (a i ≠ 0)) + v), ← hsplit]; exact hP i)
    rw [← hv, hforce, hE]
    exact encode_smul _ _ _ _ _ _
  intro x
  rw [onData_eval φ a x hi, hE]
  have he (c : F) : E (c • base1) = c • E base1 := encode_smul _ _ _ _ _ _
  rw [← he, hq]
  exact query_eval _


private abbrev Data (r : ℕ) := Fin r → F

private theorem extendData {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K]
    {r : ℕ} (ι : Data r →ₗ[F] K) (hinj : Function.Injective ι)
    (hk : 2*(r+4) ≤ finrank F K) :
    ∃ e : (V × Data r) →ₗ[F] K, Function.Injective e ∧ ∀ x, e (0,x) = ι x := by
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl ι.range
  have hdim := Submodule.finrank_add_eq_of_isCompl hW
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun] at hdim
  have h4 : finrank F V = 4 := by simp [V, Module.finrank_prod]
  obtain ⟨j, hj⟩ := finrank_le_iff_exists_linearMap.mp
    (show finrank F V ≤ finrank F W by omega)
  let e := (W.subtype.comp j).coprod ι
  have he (v : V) (x : Data r) : e (v,x) = (j v : K) + ι x := by
    simp [e, LinearMap.coprod_apply]
  refine ⟨e, (injective_iff_map_eq_zero e).mpr ?_, fun x => by rw [he]; simp⟩
  rintro ⟨v,x⟩ hx
  rw [he] at hx
  have hv : (j v : K) = 0 := by
    have h : (j v : K) ∈ ι.range ⊓ W := ⟨by
      rw [eq_neg_of_add_eq_zero_left hx]
      exact ι.range.neg_mem ⟨x,rfl⟩, (j v).property⟩
    rw [hW.inf_eq_bot] at h
    exact (Submodule.mem_bot F).mp h
  have hv0 : v = 0 := hj (Subtype.ext (by rw [hv, map_zero]; rfl))
  rw [hv, zero_add] at hx
  rw [hv0, hinj (hx.trans (map_zero ι).symm)]
  rfl

private def basePt {r : ℕ} : Fin 10 ⊕ (Fin 4 × Fin r) → V × Data r
  | .inl m => (anchors m, 0)
  | .inr (m,i) => (cuts m, Pi.single i 1)

private def pinPt {r : ℕ} (p : Fin r × Bool) : V × Data r :=
  (pinVec p.2, Pi.single p.1 1)

private theorem single_ne_zero {r : ℕ} (i : Fin r) : (Pi.single i (1:F) : Data r) ≠ 0 := by
  intro h
  have := congrFun h i
  simp at this

private theorem single_index {r : ℕ} {i j : Fin r}
    (h : (Pi.single i (1:F) : Data r) = Pi.single j 1) : i = j := by
  by_contra hne
  have := congrFun h i
  simp [Pi.single_apply, hne] at this

private theorem basePt_inj {r : ℕ} : Function.Injective (@basePt r) := by
  rintro (m | ⟨m,i⟩) (m' | ⟨m',i'⟩) h <;> simp only [basePt, Prod.mk.injEq] at h
  · rw [anchor_inj h.1]
  · exact absurd h.2.symm (single_ne_zero i')
  · exact absurd h.2 (single_ne_zero i)
  · rw [cut_inj h.1, single_index h.2]

private theorem basePt_fst {r : ℕ} (i : Fin 10 ⊕ (Fin 4 × Fin r)) : (basePt i).1 ≠ 0 := by
  rcases i with m | ⟨m,i⟩
  · exact anchor_ne m
  · exact cut_ne m

private theorem pinPt_inj {r : ℕ} : Function.Injective (@pinPt r) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  exact Prod.ext (single_index (congrArg Prod.snd h)) (pin_inj (congrArg Prod.fst h))

private theorem basePt_ne_pinPt {r : ℕ} (i : Fin 10 ⊕ (Fin 4 × Fin r)) (p : Fin r × Bool) :
    basePt i ≠ pinPt p := by
  rcases i with m | ⟨m,i⟩
  · exact fun h => single_ne_zero p.1 (congrArg Prod.snd h).symm
  · exact fun h => cut_not_pin m p.2 (congrArg Prod.fst h)

private def mapWitness {r : ℕ} (a : Data r) : (V × Data r) →ₗ[F] V where
  toFun p := p.1 + dotProduct a p.2 • base1
  map_add' p s := by
    change (p.1 + s.1) + dotProduct a (p.2 + s.2) • base1 = _
    rw [dotProduct_add, add_smul]
    abel
  map_smul' b p := by
    change b • p.1 + dotProduct a (b • p.2) • base1 = _
    rw [dotProduct_smul, smul_add, smul_smul]
    rfl

private def testVec {K : Type} [Field K] [Algebra F K]
    (u : Fin 1 × Fin 2 → K) (f : Fin 1 × Fin 2 → K →ₗ[F] F) : K →ₗ[F] V :=
  ((f (0,0)).comp (LinearMap.mulRight F (u (0,0)))).prod
    (((f (0,1)).comp (LinearMap.mulRight F (u (0,1)))).prod
      (((f (0,0)).comp (LinearMap.mulRight F (u (0,1)))).prod
        ((f (0,1)).comp (LinearMap.mulRight F (u (0,0))))))

private theorem gadgetPrice {K : Type} [Field K] [DecidableEq K] [Algebra F K] [FiniteDimensional F K]
    (odd : finrank F K % 2 = 1) {r : ℕ} (hk : 2*(r+4) ≤ finrank F K)
    (ι : Data r →ₗ[F] K) (hinj : Function.Injective ι) :
    ∃ (C : Finset K) (pin : Fin r × Bool → K),
      C.card = 10+4*r ∧ (∀ z ∈ C, z ≠ 0 ∧ z⁻¹ ∉ ι.range) ∧
      Function.Injective pin ∧ (∀ p, pin p ≠ 0 ∧ pin p ∉ C ∧ (pin p)⁻¹ ∉ ι.range) ∧
      ∀ (Srv : Finset K → Prop),
        (∀ Y : Finset K, (0 : K) ∉ Y → (Srv Y ↔
          ∃ (u : Fin 1 × Fin 2 → K) (f : Fin 1 × Fin 2 → K →ₗ[F] F),
            ∀ z ∈ Y, q (testVec u f z⁻¹) = 0)) →
        ∀ (X : Finset (Data r)) (a : Data r) (d : ℕ), (0 : Data r) ∉ X →
          let Z := X.image (fun x => (ι x)⁻¹)
          let T := C ∪ Finset.univ.image (fun i : Fin r => pin (i, decide (a i ≠ 0)))
          (∃ D : Finset K, D ⊆ Z ∧ D.card ≤ d ∧ Srv ((Z \ D) ∪ T)) ↔
            (X.filter (fun x => dotProduct a x = 0)).card ≤ d := by
  classical
  obtain ⟨e, he, hι⟩ := extendData ι hinj hk
  let val (p : V × Data r) : K := (e p)⁻¹
  have hval : Function.Injective val := inv_injective.comp he
  have hout (p : V × Data r) (hp : p.1 ≠ 0) : (val p)⁻¹ ∉ ι.range := by
    rintro ⟨x, hx⟩
    change ι x = (e p)⁻¹⁻¹ at hx
    rw [inv_inv, ← hι] at hx
    exact hp (congrArg Prod.fst (he hx)).symm
  have hval0 (p : V × Data r) (hp : p.1 ≠ 0) : val p ≠ 0 := by
    intro h
    exact hout p hp ⟨0, by rw [h, inv_zero, map_zero]⟩
  let C : Finset K := Finset.univ.image (val ∘ basePt)
  let pin (p : Fin r × Bool) := val (pinPt p)
  have hC (z) (hz : z ∈ C) : z ≠ 0 ∧ z⁻¹ ∉ ι.range := by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨hval0 _ (basePt_fst i), hout _ (basePt_fst i)⟩
  have hpin (p : Fin r × Bool) : pin p ≠ 0 ∧ pin p ∉ C ∧ (pin p)⁻¹ ∉ ι.range := by
    refine ⟨hval0 _ (pin_ne _), ?_, hout _ (pin_ne _)⟩
    rintro hp
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hp
    exact basePt_ne_pinPt i p (hval hi)
  refine ⟨C, pin, ?_, hC, hval.comp pinPt_inj, hpin, ?_⟩
  · rw [Finset.card_image_of_injective _ (hval.comp basePt_inj)]
    simp
  intro Srv hSrv X a d hX Z T
  have hd : 2 * finrank F (V × Data r) < finrank F K := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, show finrank F V = 4 by simp [V, Module.finrank_prod]]
    omega
  let w : Data r → K := fun x => (ι x)⁻¹
  have hw : Function.Injective w := inv_injective.comp hinj
  have hvalw (x : Data r) : val (0,x) = w x := by rw [show val (0,x) = (e (0,x))⁻¹ from rfl, hι]
  have hT0 : (0 : K) ∉ T := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact (hC 0 h).1 rfl
    · obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
      exact (hpin _).1 hi
  have hZ0 : (0 : K) ∉ Z := by
    intro h
    obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp h
    have hx' : x = 0 := hw ((show w x = 0 from heq).trans (show 0 = w 0 by simp [w]))
    exact hX (hx' ▸ hx)
  have hreduce (E : Finset K) (hE : E ⊆ Z) :
      Srv (E ∪ T) ↔ ∀ x : Data r, w x ∈ E → dotProduct a x ≠ 0 := by
    rw [hSrv _ (fun h => (Finset.mem_union.mp h).elim (fun hh => hZ0 (hE hh)) hT0)]
    constructor
    · rintro ⟨u, f, hgood⟩
      let φ := (testVec u f).comp e
      have hp (p : V × Data r) (h : val p ∈ E ∪ T) : q (φ p) = 0 := by
        simpa only [φ, LinearMap.comp_apply, val, inv_inv] using hgood (val p) h
      have hbase (m : Fin 10 ⊕ (Fin 4 × Fin r)) : val (basePt m) ∈ E ∪ T := by
        apply Finset.mem_union_right
        apply Finset.mem_union_left
        exact Finset.mem_image_of_mem (val ∘ basePt) (Finset.mem_univ m)
      have hpt (i : Fin r) : pin (i, decide (a i ≠ 0)) ∈ E ∪ T := by
        apply Finset.mem_union_right
        apply Finset.mem_union_right
        exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      have hg := gadgetMap φ a (fun m => hp _ (hbase (.inl m)))
        (fun i m => hp _ (hbase (.inr (m,i)))) (fun i => hp _ (hpt i))
      intro x hx
      apply (hg x).mp
      apply hp
      exact Finset.mem_union_left _ (by rwa [hvalw])
    · intro hgood
      obtain ⟨t,f0,f1,hf⟩ := realize e he hd (mapWitness a)
      let u : Fin 1 × Fin 2 → K := fun p => if p.2 = 0 then 1 else t
      let f : Fin 1 × Fin 2 → K →ₗ[F] F := fun p => if p.2 = 0 then f0 else f1
      refine ⟨u,f,?_⟩
      have hp (p : V × Data r) : testVec u f (val p)⁻¹ = p.1 + dotProduct a p.2 • base1 := by
        rw [show (val p)⁻¹ = e p by exact inv_inv _]
        exact hf p
      intro z hz
      rcases Finset.mem_union.mp hz with hz | hz
      · obtain ⟨x,hx,hxz⟩ := Finset.mem_image.mp (hE hz)
        change w x = z at hxz
        rw [← hxz] at hz ⊢
        rw [← hvalw, hp, zero_add]
        exact (query_eval _).mpr (hgood x hz)
      · rcases Finset.mem_union.mp hz with hz | hz
        · obtain ⟨m,-,rfl⟩ := Finset.mem_image.mp hz
          change q (testVec u f (val (basePt m))⁻¹) = 0
          rw [hp]
          rcases m with m | ⟨m,i⟩
          · simpa [basePt] using anchor_mem m
          · simpa only [basePt, dotProduct_single_one] using cut_eval (a i) m
        · obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hz
          change q (testVec u f (val (pinPt (i,decide (a i ≠ 0))))⁻¹) = 0
          rw [hp]
          simpa only [pinPt, dotProduct_single_one] using pin_eval (a i)
  let B := X.filter (fun x => dotProduct a x = 0)
  have hBc : (B.image w).card = B.card := Finset.card_image_of_injective _ hw
  have hBZ : B.image w ⊆ Z := Finset.image_subset_image (Finset.filter_subset _ _)
  constructor
  · rintro ⟨D, hD, hcard, hS⟩
    have hgood := (hreduce (Z \ D) Finset.sdiff_subset).mp hS
    have hBD : B.image w ⊆ D := by
      intro y hy
      by_contra hyD
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      exact hgood x (Finset.mem_sdiff.mpr ⟨hBZ hy,hyD⟩) (Finset.mem_filter.mp hx).2
    exact (hBc ▸ Finset.card_le_card hBD).trans hcard
  · intro hcard
    refine ⟨B.image w, hBZ, hBc.trans_le hcard, (hreduce _ Finset.sdiff_subset).mpr ?_⟩
    intro x hx hzero
    have hxZ := (Finset.mem_sdiff.mp hx).1
    obtain ⟨y,hy,hyx⟩ := Finset.mem_image.mp hxZ
    have hy' : y = x := hw hyx
    subst y
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_image_of_mem w (Finset.mem_filter.mpr ⟨hy,hzero⟩))

open scoped BigOperators

private abbrev WalshV (r : ℕ) := Fin r → ZMod 2

private def walshPrice {r : ℕ} (X : Finset (WalshV r)) (a : WalshV r) : ℕ :=
  (X.filter (fun x => dotProduct a x = 0)).card

private def walshChi {r : ℕ} (a x : WalshV r) : ℚ :=
  if dotProduct a x = 0 then 1 else -1

private lemma walshZModCases (c : ZMod 2) : c = 0 ∨ c = 1 := by
  revert c; decide

private lemma walshAddSelf {r : ℕ} (a : WalshV r) : a + a = 0 := by
  funext i
  rcases walshZModCases (a i) with h | h <;> change a i + a i = 0 <;> rw [h] <;> decide

private lemma walshSubAsAdd {r : ℕ} (a b : WalshV r) : a - b = a + b := by
  rw [sub_eq_add_neg, neg_eq_of_add_eq_zero_right (walshAddSelf b)]

private lemma walshChiComm {r : ℕ} (a x : WalshV r) : walshChi a x = walshChi x a := by
  simp only [walshChi, dotProduct_comm a x]

private lemma walshChiAdd {r : ℕ} (a x y : WalshV r) :
    walshChi a (x + y) = walshChi a x * walshChi a y := by
  unfold walshChi
  rw [dotProduct_add]
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  rcases walshZModCases (dotProduct a x) with hx | hx <;>
    rcases walshZModCases (dotProduct a y) with hy | hy <;> simp [hx, hy, h11]

private lemma walshChiSub {r : ℕ} (a q x : WalshV r) :
    walshChi (a - q) x = walshChi a x * walshChi q x := by
  rw [walshChiComm (a - q), walshSubAsAdd, walshChiAdd, walshChiComm x a, walshChiComm x q]

private lemma walshChiEq {r : ℕ} {a x y : WalshV r} :
    walshChi a x = walshChi a y ↔ dotProduct a x = dotProduct a y := by
  rcases walshZModCases (dotProduct a x) with hx | hx <;>
    rcases walshZModCases (dotProduct a y) with hy | hy <;> norm_num [walshChi, hx, hy]

private lemma walshChiSigns {r : ℕ} (a x : WalshV r) :
    walshChi a x = 1 ∨ walshChi a x = -1 := by
  unfold walshChi; split_ifs <;> simp

private lemma walshChiSq {r : ℕ} (a x : WalshV r) : walshChi a x ^ 2 = 1 := by
  rcases walshChiSigns a x with h | h <;> norm_num [h]

-- Character cancellation adapted from L_lib_1029.lean at 7e2e961809020ba7a519a7234452b1f8056794f0.
private lemma walshSumChi {r : ℕ} (a : WalshV r) :
    ∑ x : WalshV r, walshChi a x = if a = 0 then (2 : ℚ) ^ r else 0 := by
  by_cases ha : a = 0
  · subst a
    have h : Fintype.card (WalshV r) = 2 ^ r := by simp [WalshV, ZMod.card]
    simp only [walshChi, zero_dotProduct, ite_true, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
    exact_mod_cast h
  · simp only [ha, ite_false]
    have hex : ∃ i : Fin r, a i ≠ 0 := by
      by_contra h
      push Not at h
      exact ha (funext h)
    obtain ⟨i, hi⟩ := hex
    have hai : a i = 1 := (walshZModCases (a i)).resolve_left hi
    let e : WalshV r := Pi.single i (1 : ZMod 2)
    have he : walshChi a e = -1 := by
      have hdot : dotProduct a e = 1 := by
        unfold dotProduct
        rw [Finset.sum_eq_single i]
        · simp [e, hai]
        · intro j _ hji; simp [e, Pi.single_eq_of_ne hji]
        · intro hn; exact (hn (Finset.mem_univ i)).elim
      norm_num [walshChi, hdot]
    let eqv : WalshV r ≃ WalshV r := Equiv.addRight e
    have hs : ∑ x : WalshV r, walshChi a x = ∑ x : WalshV r, walshChi a (x + e) :=
      (Fintype.sum_equiv eqv _ _ (fun _ => rfl)).symm
    simp_rw [walshChiAdd, he, mul_neg_one, Finset.sum_neg_distrib] at hs
    linarith

private def walshTransform {r : ℕ} (f : WalshV r → ℚ) (a : WalshV r) : ℚ :=
  ∑ x, f x * walshChi a x

private lemma walshInverse {r : ℕ} (f : WalshV r → ℚ) (x : WalshV r) :
    ∑ a, walshTransform f a * walshChi a x = (2 : ℚ) ^ r * f x := by
  calc
    _ = ∑ a : WalshV r, ∑ y : WalshV r, f y * walshChi (y - x) a := by
      unfold walshTransform
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [walshChiSub, walshChiComm y a, walshChiComm x a, mul_assoc]
    _ = ∑ y : WalshV r, f y * ∑ a : WalshV r, walshChi (y - x) a := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = (2 : ℚ) ^ r * f x := by
      simp_rw [walshSumChi, sub_eq_zero, mul_ite, mul_zero]
      simp [mul_comm]

private lemma walshParseval {r : ℕ} (f : WalshV r → ℚ) :
    ∑ a, walshTransform f a ^ 2 = (2 : ℚ) ^ r * ∑ x, f x ^ 2 := by
  calc
    _ = ∑ a : WalshV r, ∑ x : WalshV r, f x * (walshTransform f a * walshChi a x) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      simp_rw [← mul_left_comm (walshTransform f a), ← Finset.mul_sum]
      rw [← walshTransform, pow_two]
    _ = ∑ x : WalshV r, f x * ∑ a : WalshV r, walshTransform f a * walshChi a x := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by
      simp_rw [walshInverse, Finset.mul_sum, pow_two, mul_left_comm]

private def walshIndicator {r : ℕ} (X : Finset (WalshV r)) (x : WalshV r) : ℚ :=
  if x ∈ X then 1 else 0

private lemma walshTransformIndicator {r : ℕ} (X : Finset (WalshV r)) (a : WalshV r) :
    walshTransform (walshIndicator X) a = 2 * (walshPrice X a : ℚ) - X.card := by
  have h : ∑ x ∈ X, ((if dotProduct a x = 0 then 1 else 0) : ℚ) =
      (walshPrice X a : ℚ) := by
    rw [walshPrice, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul, mul_one]
  calc
    _ = ∑ x ∈ X, walshChi a x := by
      rw [walshTransform, ← Finset.sum_subset (Finset.subset_univ X) (f := fun x =>
        walshIndicator X x * walshChi a x) (by simp +contextual [walshIndicator])]
      exact Finset.sum_congr rfl fun x hx => by simp [walshIndicator, hx]
    _ = ∑ x ∈ X, (2 * (if dotProduct a x = 0 then 1 else 0) - 1) := by
      exact Finset.sum_congr rfl fun x _ => by unfold walshChi; split_ifs <;> norm_num
    _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h, Finset.sum_const,
      nsmul_eq_mul, mul_one]

private lemma walshSumOn {α : Type*} [Fintype α] (D : Finset α) (g : α → ℚ)
    (h : ∀ x, x ∉ D → g x = 0) : ∑ x, g x = ∑ x ∈ D, g x :=
  (Finset.sum_subset (Finset.subset_univ D) fun x _ hx => h x hx).symm

private lemma walshEqAtBound {α : Type*} (D : Finset α) (f : α → ℚ)
    (hs : (∑ x ∈ D, f x) = D.card) (hf : ∀ x ∈ D, f x ≤ 1) :
    ∀ x ∈ D, f x = 1 := by
  refine (Finset.sum_eq_sum_iff_of_le hf).mp ?_
  simpa using hs

set_option maxHeartbeats 1000000 in
lemma walshPriceClass {r t : ℕ} (ht₀ : 1 ≤ t) (ht : t < r)
    (J X Y : Finset (Fin r → ZMod 2)) (hJ : J.card ≤ 2 ^ (r - t))
    (hX : X.card = 2 ^ (t - 1)) (hY : Y.card = 2 ^ (t - 1)) (hne : X ≠ Y)
    (hprice : ∀ a, a ∉ J → (X.filter (fun x => dotProduct a x = 0)).card =
      (Y.filter (fun x => dotProduct a x = 0)).card) :
    ∃ (H : Submodule (ZMod 2) (Fin r → ZMod 2)) (p q : Fin r → ZMod 2) (b : ZMod 2),
      Module.finrank (ZMod 2) H = t ∧ (∃ h ∈ H, dotProduct q h ≠ 0) ∧
      (∀ x, x ∈ X ↔ x-p ∈ H ∧ dotProduct q x = b) ∧
      (∀ x, x ∈ Y ↔ x-p ∈ H ∧ dotProduct q x ≠ b) ∧
      (∀ a, a ∈ J ↔ ∀ h ∈ H, dotProduct (a-q) h = 0) := by
  classical
  let f : WalshV r → ℚ := fun x => walshIndicator X x - walshIndicator Y x
  let D : Finset (WalshV r) := Finset.univ.filter (fun x => f x ≠ 0)
  let w := walshTransform f
  let s : ℚ := D.card
  have hD (x : WalshV r) : x ∈ D ↔ f x ≠ 0 := by simp [D]
  have hDsub : D ⊆ X ∪ Y := by
    intro x hx
    by_contra h
    have h' := Finset.notMem_union.mp h
    exact (hD x).mp hx (by simp [f, walshIndicator, h'.1, h'.2])
  have hDne : D.Nonempty := by
    by_contra h
    apply hne
    ext x
    have hzero : f x = 0 := not_not.mp (fun hx => h ⟨x, (hD x).mpr hx⟩)
    by_cases h1 : x ∈ X <;> by_cases h2 : x ∈ Y <;>
      simp [f, walshIndicator, h1, h2] at hzero ⊢
  obtain ⟨p, hp⟩ := hDne
  have hs : 0 < s := by
    change 0 < (D.card : ℚ)
    exact_mod_cast (Finset.card_pos.mpr ⟨p, hp⟩ : 0 < D.card)
  have hsign (x : WalshV r) (hx : x ∈ D) : f x = 1 ∨ f x = -1 := by
    have hn := (hD x).mp hx
    by_cases h1 : x ∈ X <;> by_cases h2 : x ∈ Y
    · exact (hn (by simp [f, walshIndicator, h1, h2])).elim
    · left; norm_num [f, walshIndicator, h1, h2]
    · right; norm_num [f, walshIndicator, h1, h2]
    · exact (hn (by simp [f, walshIndicator, h1, h2])).elim
  have hsq (x : WalshV r) (hx : x ∈ D) : f x ^ 2 = 1 := by
    rcases hsign x hx with h | h <;> norm_num [h]
  have hzero (x : WalshV r) (hx : x ∉ D) : f x = 0 :=
    not_not.mp (fun h => hx ((hD x).mpr h))
  have hwzero (a : WalshV r) (ha : a ∉ J) : w a = 0 := by
    have hsub : w a = walshTransform (walshIndicator X) a - walshTransform (walshIndicator Y) a := by
      unfold w walshTransform f
      simp only [sub_mul, Finset.sum_sub_distrib]
    rw [hsub, walshTransformIndicator, walshTransformIndicator, hX, hY]
    have he : walshPrice X a = walshPrice Y a := hprice a ha
    rw [he, sub_self]
  have hwsum (a : WalshV r) : w a = ∑ x ∈ D, f x * walshChi a x :=
    walshSumOn D _ (fun x h => by rw [hzero x h, zero_mul])
  have hprod (a x : WalshV r) (hx : x ∈ D) :
      f x * walshChi a x = 1 ∨ f x * walshChi a x = -1 := by
    rcases hsign x hx with h | h <;> rcases walshChiSigns a x with k | k <;> norm_num [h, k]
  have hwlo (a : WalshV r) : -s ≤ w a := by
    rw [hwsum]
    calc
      _ = ∑ _x ∈ D, (-1 : ℚ) := by simp [s, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum (fun x hx => by rcases hprod a x hx with h | h <;> norm_num [h])
  have hwhi (a : WalshV r) : w a ≤ s := by
    rw [hwsum]
    calc
      _ ≤ ∑ _x ∈ D, (1 : ℚ) := Finset.sum_le_sum (fun x hx => by
        rcases hprod a x hx with h | h <;> norm_num [h])
      _ = _ := by simp [s, nsmul_eq_mul]
  have hwb (a : WalshV r) : w a ^ 2 ≤ s ^ 2 := by
    have hnn : 0 ≤ s + w a := by linarith [hwlo a]
    nlinarith [mul_nonneg (sub_nonneg.mpr (hwhi a)) hnn]
  have hps : (∑ a ∈ J, w a ^ 2) = (2 : ℚ) ^ r * s := by
    rw [← walshSumOn J (fun a => w a ^ 2) (fun a ha => by simp [hwzero a ha]), walshParseval,
      walshSumOn D (fun x => f x ^ 2) (fun x hx => by simp [hzero x hx])]
    congr 1
    rw [Finset.sum_congr rfl (fun x hx => hsq x hx)]
    simp [s]
  have hu : (X ∪ Y).card ≤ 2 ^ t := by
    calc
      _ ≤ X.card + Y.card := Finset.card_union_le ..
      _ = (2 : ℕ) ^ (t - 1) * 2 := by rw [hX, hY]; ring
      _ = _ := by rw [← pow_succ, Nat.sub_add_cancel ht₀]
  have hsu : s ≤ (2 : ℚ) ^ t := by
    change (D.card : ℚ) ≤ _
    exact_mod_cast (Finset.card_le_card hDsub).trans hu
  have hpow : (2 : ℚ) ^ r = (2 : ℚ) ^ (r-t) * (2 : ℚ) ^ t := by
    rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt ht)]
  have hsumle : (∑ a ∈ J, w a ^ 2) ≤ (J.card : ℚ) * s ^ 2 := by
    simpa [Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := J) (fun a _ => hwb a) : ∑ a ∈ J, w a ^ 2 ≤ ∑ _a ∈ J, s ^ 2)
  have hJs : (J.card : ℚ) ≤ (2 : ℚ) ^ (r-t) := by exact_mod_cast hJ
  have hsl : (2 : ℚ) ^ t ≤ s := by
    have hb := hsumle.trans (mul_le_mul_of_nonneg_right hJs (sq_nonneg s))
    rw [hps, hpow, pow_two, mul_assoc, mul_le_mul_iff_right₀ (by positivity : (0 : ℚ) < 2^(r-t))] at hb
    exact (mul_le_mul_iff_left₀ hs).mp hb
  have hse := le_antisymm hsu hsl
  have hsumEq : (∑ a ∈ J, w a ^ 2) = ∑ _a ∈ J, s ^ 2 := by
    have hl : (2 : ℚ) ^ (r-t) * s ^ 2 = (2 : ℚ) ^ r * s := by rw [hpow, ← hse]; ring
    have hle := mul_le_mul_of_nonneg_right hJs (sq_nonneg s)
    rw [hl, ← hps] at hle
    simpa [Finset.sum_const, nsmul_eq_mul] using le_antisymm hsumle hle
  have hwsq (a : WalshV r) (ha : a ∈ J) : w a ^ 2 = s ^ 2 :=
    (Finset.sum_eq_sum_iff_of_le fun a _ => hwb a).mp hsumEq a ha
  have hWJ (a : WalshV r) : a ∈ J ↔ w a ≠ 0 := by
    refine ⟨fun ha hw => ?_, fun hw => by_contra fun ha => hw (hwzero a ha)⟩
    have h := hwsq a ha
    rw [hw] at h
    nlinarith
  have hJne : J.Nonempty := by
    by_contra h
    have he : J = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    have h := hps
    rw [he, Finset.sum_empty] at h
    exact (ne_of_gt (mul_pos (by positivity : (0 : ℚ) < 2^r) hs)) h.symm
  obtain ⟨q, hq⟩ := hJne
  have halign (a : WalshV r) (ha : a ∈ J) (x : WalshV r) (hx : x ∈ D) :
      f x * walshChi a x = f p * walshChi a p := by
    have hfact : (w a - s) * (w a + s) = 0 := by nlinarith [hwsq a ha]
    rcases mul_eq_zero.mp hfact with h | h
    · have hpos : w a = s := by linarith
      have hpoint := walshEqAtBound D (fun x => f x * walshChi a x)
        ((hwsum a).symm.trans hpos) (fun y hy => by
          rcases hprod a y hy with k | k <;> norm_num [k])
      exact (hpoint x hx).trans (hpoint p hp).symm
    · have hneg : -w a = s := by linarith
      have hpoint := walshEqAtBound D (fun x => -(f x * walshChi a x))
        (by rw [Finset.sum_neg_distrib, ← hwsum]; exact hneg) (fun y hy => by
          rcases hprod a y hy with k | k <;> norm_num [k])
      linarith [hpoint x hx, hpoint p hp]
  let H : Submodule (ZMod 2) (WalshV r) :=
    { carrier := {v | ∀ a ∈ J, dotProduct (a-q) v = 0}
      zero_mem' := by intro a ha; exact dotProduct_zero _, add_mem' := by
        intro u v hu hv a ha
        rw [dotProduct_add, hu a ha, hv a ha, add_zero]
      smul_mem' := by
        intro c v hv a ha
        rw [dotProduct_smul, hv a ha, smul_zero] }
  have hH (v : WalshV r) : v ∈ H ↔ ∀ a ∈ J, dotProduct (a-q) v = 0 := Iff.rfl
  have hflat (x : WalshV r) : x ∈ D ↔ x-p ∈ H := by
    constructor
    · intro hx
      refine (hH (x-p)).mpr fun a ha => ?_
      have he : walshChi (a-q) x = walshChi (a-q) p := by
        rw [walshChiSub, walshChiSub]
        calc
          _ = (f x * walshChi a x) * (f x * walshChi q x) := by
            linear_combination -(walshChi a x * walshChi q x) * (hsq x hx)
          _ = (f p * walshChi a p) * (f p * walshChi q p) := by
            rw [halign a ha x hx, halign q hq x hx]
          _ = _ := by linear_combination (walshChi a p * walshChi q p) * (hsq p hp)
      rw [dotProduct_sub, walshChiEq.mp he, sub_self]
    · intro hx
      have hinv (y : WalshV r) :
          (∑ a ∈ J, w a * walshChi (a-q) y) = (2 : ℚ) ^ r * f y * walshChi q y := by
        simp_rw [walshChiSub, ← mul_assoc, ← Finset.sum_mul]
        rw [← walshSumOn J (fun a => w a * walshChi a y) (fun a ha => by simp [hwzero a ha]),
          walshInverse]
      have he : (2 : ℚ) ^ r * f x * walshChi q x = (2 : ℚ) ^ r * f p * walshChi q p := by
        rw [← hinv x, ← hinv p]
        refine Finset.sum_congr rfl fun a ha => ?_
        have hh := (hH _).mp hx a ha
        rw [dotProduct_sub, sub_eq_zero] at hh
        rw [walshChiEq.mpr hh]
      by_contra hn
      rw [hzero x hn, mul_zero, zero_mul] at he
      exact (mul_ne_zero (mul_ne_zero (by positivity) ((hD p).mp hp))
        (by rcases walshChiSigns q p with h | h <;> norm_num [h])) he.symm
  have hDcard : D.card = 2 ^ t := by
    change (D.card : ℚ) = _ at hse
    exact_mod_cast hse
  have hDunion : D = X ∪ Y := Finset.eq_of_subset_of_card_le hDsub (hDcard ▸ hu)
  have hdis (x : WalshV r) : ¬ (x ∈ X ∧ x ∈ Y) := by
    rintro ⟨h1,h2⟩
    have hx : x ∈ D := hDunion.symm ▸ (Finset.mem_union_left Y h1)
    exact (hD x).mp hx (by simp [f, walshIndicator, h1, h2])
  have hXf (x : WalshV r) : x ∈ X ↔ f x = 1 := by
    by_cases h1 : x ∈ X <;> by_cases h2 : x ∈ Y
    · exact (hdis x ⟨h1, h2⟩).elim
    all_goals norm_num [f, walshIndicator, h1, h2]
  have hYf (x : WalshV r) : x ∈ Y ↔ f x = -1 := by
    by_cases h1 : x ∈ X <;> by_cases h2 : x ∈ Y
    · exact (hdis x ⟨h1, h2⟩).elim
    all_goals norm_num [f, walshIndicator, h1, h2]
  obtain ⟨u, huX⟩ : X.Nonempty := Finset.card_pos.mp (hX ▸ by positivity)
  obtain ⟨v, hvY⟩ : Y.Nonempty := Finset.card_pos.mp (hY ▸ by positivity)
  have huD : u ∈ D := hDunion.symm ▸ (Finset.mem_union_left Y huX)
  have hvD : v ∈ D := hDunion.symm ▸ (Finset.mem_union_right X hvY)
  let b := dotProduct q u
  have hsplit (x : WalshV r) (hx : x ∈ D) :
      f x = 1 ↔ dotProduct q x = b := by
    have he := (halign q hq x hx).trans (halign q hq u huD).symm
    rw [(hXf u).mp huX, one_mul] at he
    constructor
    · intro h
      rw [h, one_mul] at he
      exact walshChiEq.mp he
    · intro h
      have hh : walshChi q x = walshChi q u := walshChiEq.mpr h
      rw [hh, ← one_mul (walshChi q u)] at he
      have hn : walshChi q u ≠ 0 := by rcases walshChiSigns q u with k | k <;> norm_num [k]
      exact mul_right_cancel₀ hn (by simpa only [one_mul] using he)
  have hXsplit (x : WalshV r) : x ∈ X ↔ x-p ∈ H ∧ dotProduct q x = b := by
    rw [← hflat]
    exact ⟨fun hx => ⟨hDunion.symm ▸ (Finset.mem_union_left Y hx),
      (hsplit x (hDunion.symm ▸ (Finset.mem_union_left Y hx))).mp ((hXf x).mp hx)⟩,
      fun ⟨hx, hb⟩ => (hXf x).mpr ((hsplit x hx).mpr hb)⟩
  have hYsplit (x : WalshV r) : x ∈ Y ↔ x-p ∈ H ∧ dotProduct q x ≠ b := by
    rw [← hflat]
    constructor
    · intro hx
      have hd : x ∈ D := hDunion.symm ▸ (Finset.mem_union_right X hx)
      exact ⟨hd, fun hb => hdis x ⟨(hXf x).mpr ((hsplit x hd).mpr hb), hx⟩⟩
    · rintro ⟨hd, hb⟩
      rcases hsign x hd with h | h
      · exact (hb ((hsplit x hd).mp h)).elim
      · exact (hYf x).mpr h
  have hqH : ∃ h ∈ H, dotProduct q h ≠ 0 := by
    have hv := (hYsplit v).mp hvY
    have hu := (hXsplit u).mp huX
    refine ⟨(v-p) - (u-p), H.sub_mem hv.1 hu.1, ?_⟩
    rw [dotProduct_sub, dotProduct_sub, dotProduct_sub]
    intro he
    have he' := sub_eq_zero.mp he
    exact hv.2 ((sub_left_inj.mp he').trans hu.2)
  let e : ↥D ≃ H :=
    { toFun := fun x => ⟨x.1-p, (hflat x.1).mp x.2⟩
      invFun := fun h => ⟨h.1+p, (hflat _).mpr (by simpa only [add_sub_cancel_right] using h.2)⟩
      left_inv := fun x => Subtype.ext (sub_add_cancel x.1 p)
      right_inv := fun h => Subtype.ext (add_sub_cancel_right h.1 p) }
  let _ := Fintype.ofFinite H
  have hcardH : Fintype.card H = 2 ^ t := by
    rw [← Fintype.card_congr e, Fintype.card_coe, hDcard]
  have hrank : Module.finrank (ZMod 2) H = t := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card] at hcardH
    exact Nat.pow_right_injective (a := 2) (by decide) hcardH
  refine ⟨H, p, q, b, hrank, hqH, hXsplit, hYsplit, fun a => ⟨fun ha h hh => (hH h).mp hh a ha, ?_⟩⟩
  intro ha
  have hconst (x : WalshV r) (hx : x ∈ D) : f x * walshChi a x = f p * walshChi a p := by
    have he := ha (x-p) ((hflat x).mp hx)
    rw [dotProduct_sub, sub_eq_zero] at he
    have he' := walshChiEq.mpr he
    rw [walshChiSub, walshChiSub] at he'
    have hq' := halign q hq x hx
    linear_combination f p * walshChi q p * he' +
      walshChi q x * walshChi a x * hq' -
      f x * walshChi a x * walshChiSq q x +
      f p * walshChi a p * walshChiSq q p
  apply (hWJ a).mpr
  rw [hwsum]
  have he : (∑ x ∈ D, f x * walshChi a x) = s * (f p * walshChi a p) := by
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  rw [he]
  exact mul_ne_zero hs.ne' (by rcases hprod a p hp with h | h <;> norm_num [h])

private abbrev WCVec (r : ℕ) := Fin r → ZMod 2
private abbrev WCSub (r : ℕ) := Submodule (ZMod 2) (WCVec r)

private def wcForm (r : ℕ) : LinearMap.BilinForm (ZMod 2) (WCVec r) :=
  dotProductBilin (ZMod 2) (ZMod 2)

private abbrev wcAnn {r : ℕ} (H : WCSub r) := (wcForm r).orthogonal H

private theorem wc_mem_ann {r : ℕ} {H : WCSub r} {x : WCVec r} :
    x ∈ wcAnn H ↔ ∀ h ∈ H, dotProduct x h = 0 := by
  change (∀ h ∈ H, dotProduct h x = 0) ↔ _
  exact forall_congr' fun h => by rw [dotProduct_comm h x]

private theorem wc_nondegenerate (r : ℕ) : (wcForm r).Nondegenerate := by
  constructor
  · exact dotProduct_eq_zero
  · intro x hx
    exact dotProduct_eq_zero x (fun y => by rw [dotProduct_comm]; exact hx y)

private theorem wc_ann_ann {r : ℕ} (H : WCSub r) : wcAnn (wcAnn H) = H :=
  LinearMap.BilinForm.orthogonal_orthogonal (wc_nondegenerate r)
    (fun x y h => (dotProduct_comm x y).symm.trans h) H

private theorem wc_dim (r : ℕ) : Module.finrank (ZMod 2) (WCVec r) = r := by
  simp [Module.finrank_fintype_fun_eq_card]

private theorem wc_ann_dim {r : ℕ} (H : WCSub r) :
    Module.finrank (ZMod 2) (wcAnn H) = r - Module.finrank (ZMod 2) H := by
  rw [LinearMap.BilinForm.finrank_orthogonal (wc_nondegenerate r), wc_dim]

private theorem wc_direction_eq {r : ℕ} (J : Finset (WCVec r)) {A B : WCSub r} {q q' : WCVec r}
    (hJ : ∀ a, a ∈ J ↔ a - q ∈ A) (hJ' : ∀ a, a ∈ J ↔ a - q' ∈ B) : A = B := by
  have hq : q - q' ∈ B := (hJ' q).mp ((hJ q).mpr (by simp))
  ext u
  calc
    u ∈ A ↔ u + q ∈ J := by rw [hJ, add_sub_cancel_right]
    _ ↔ u + (q - q') ∈ B := by rw [hJ', add_sub_assoc]
    _ ↔ u ∈ B := B.add_mem_iff_left hq

private theorem wc_mk_eq {r : ℕ} (H : WCSub r) (x p : WCVec r) :
    H.mkQ x = H.mkQ p ↔ x - p ∈ H :=
  Submodule.Quotient.eq H

private abbrev wcPrice {r : ℕ} (X : Finset (WCVec r)) (a : WCVec r) :=
  (X.filter (fun x => dotProduct a x = 0)).card

private noncomputable def wcPair {r : ℕ} (H : WCSub r) (q : WCVec r)
    (C : WCVec r ⧸ H) (b : ZMod 2) : Finset (WCVec r) × Finset (WCVec r) := by
  classical
  exact (Finset.univ.filter (fun x => H.mkQ x = C ∧ dotProduct q x = b),
    Finset.univ.filter (fun x => H.mkQ x = C ∧ dotProduct q x ≠ b))

private theorem wc_mem_left {r : ℕ} {H : WCSub r} {q x : WCVec r}
    {C : WCVec r ⧸ H} {b : ZMod 2} :
    x ∈ (wcPair H q C b).1 ↔ H.mkQ x = C ∧ dotProduct q x = b := by
  classical
  simp only [wcPair, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem wc_mem_right {r : ℕ} {H : WCSub r} {q x : WCVec r}
    {C : WCVec r ⧸ H} {b : ZMod 2} :
    x ∈ (wcPair H q C b).2 ↔ H.mkQ x = C ∧ dotProduct q x ≠ b := by
  classical
  simp only [wcPair, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem wc_one {z : ZMod 2} (hz : z ≠ 0) : z = 1 := by
  fin_cases z <;> first | exact (hz rfl).elim | rfl

private theorem wc_flip (s b : ZMod 2) : (s + 1 ≠ b) ↔ s = b := by
  by_cases hs : s = 0 <;> by_cases hb : b = 0
  · rw [hs, hb]; decide
  · rw [hs, wc_one hb]; decide
  · rw [wc_one hs, hb]; decide
  · rw [wc_one hs, wc_one hb]; decide

-- Translation by h interchanges the halves and does not change the tested price.
private theorem wc_translate {r : ℕ} {H : WCSub r} {q a h : WCVec r} {C : WCVec r ⧸ H}
    {b : ZMod 2} (hh : h ∈ H) (hq : dotProduct q h ≠ 0) (ha : dotProduct a h = 0) :
    wcPrice (wcPair H q C b).1 a = wcPrice (wcPair H q C b).2 a := by
  have hz : H.mkQ h = 0 := (Submodule.Quotient.mk_eq_zero H).mpr hh
  apply Finset.card_equiv (Equiv.addRight h)
  intro x
  change x ∈ ((wcPair H q C b).1.filter fun y => dotProduct a y = 0) ↔
    x + h ∈ ((wcPair H q C b).2.filter fun y => dotProduct a y = 0)
  simp only [Finset.mem_filter, wc_mem_left, wc_mem_right, map_add, hz, add_zero,
    dotProduct_add, ha, wc_one hq, wc_flip]

private theorem wc_translate_exists {r : ℕ} {H : WCSub r} {q a : WCVec r}
    (hq : ∃ h ∈ H, dotProduct q h ≠ 0) (ha : a - q ∉ wcAnn H) :
    ∃ h ∈ H, dotProduct q h ≠ 0 ∧ dotProduct a h = 0 := by
  obtain ⟨h₀, hh₀, hq₀⟩ := hq
  by_cases ha₀ : dotProduct a h₀ = 0
  · exact ⟨h₀, hh₀, hq₀, ha₀⟩
  obtain ⟨h₁, hh₁, hd⟩ : ∃ h ∈ H, dotProduct (a - q) h ≠ 0 := by
    by_contra! hn
    exact ha (wc_mem_ann.mpr hn)
  rw [sub_dotProduct, sub_ne_zero] at hd
  by_cases hq₁ : dotProduct q h₁ = 0
  · have ha₁ : dotProduct a h₁ = 1 := wc_one (by simpa [hq₁] using hd)
    refine ⟨h₀ + h₁, H.add_mem hh₀ hh₁, ?_, ?_⟩
    · simpa only [dotProduct_add, hq₁, add_zero] using hq₀
    · rw [dotProduct_add, wc_one ha₀, ha₁]
      decide
  · have ha₁ : dotProduct a h₁ = 0 := by
      by_contra hn
      exact hd ((wc_one hn).trans (wc_one hq₁).symm)
    exact ⟨h₁, hh₁, hq₁, ha₁⟩

private theorem wc_fiber_card {r : ℕ} (H : WCSub r) (C : WCVec r ⧸ H) :
    Nat.card {x : WCVec r // H.mkQ x = C} = 2 ^ Module.finrank (ZMod 2) H := by
  obtain ⟨p, hp⟩ := H.mkQ_surjective C
  let e : H ≃ {x : WCVec r // H.mkQ x = C} :=
    { toFun := fun h => ⟨(h : WCVec r) + p, by
        have hz : H.mkQ (h : WCVec r) = 0 := (Submodule.Quotient.mk_eq_zero H).mpr h.property
        simp only [map_add, hz, zero_add, hp]⟩
      invFun := fun x => ⟨(x : WCVec r) - p, (wc_mk_eq H x p).mp (x.property.trans hp.symm)⟩
      left_inv := fun h => Subtype.ext (add_sub_cancel_right (h : WCVec r) p)
      right_inv := fun x => Subtype.ext (sub_add_cancel (x : WCVec r) p) }
  rw [← Nat.card_congr e, Module.natCard_eq_pow_finrank (K := ZMod 2),
    Nat.card_eq_fintype_card, ZMod.card]

private theorem wc_half_cards {r t : ℕ} (ht : 1 ≤ t) {H : WCSub r} {q : WCVec r}
    (hH : Module.finrank (ZMod 2) H = t) (hq : ∃ h ∈ H, dotProduct q h ≠ 0)
    (C : WCVec r ⧸ H) (b : ZMod 2) :
    (wcPair H q C b).1.card = 2 ^ (t - 1) ∧ (wcPair H q C b).2.card = 2 ^ (t - 1) := by
  classical
  obtain ⟨h, hh, hqh⟩ := hq
  have he : (wcPair H q C b).1.card = (wcPair H q C b).2.card := by
    simpa [wcPrice] using wc_translate (C := C) (b := b) (a := 0) hh hqh (by simp)
  have hd : Disjoint (wcPair H q C b).1 (wcPair H q C b).2 := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (wc_mem_right.mp hy).2 (wc_mem_left.mp hx).2
  have hs : ((wcPair H q C b).1 ∪ (wcPair H q C b).2).card = 2^t := by
    calc
      _ = Nat.card {x : WCVec r // H.mkQ x = C} := (Nat.subtype_card _ (by
        intro x
        rw [Finset.mem_union, wc_mem_left, wc_mem_right]
        by_cases hb : dotProduct q x = b <;> simp [hb])).symm
      _ = _ := by rw [wc_fiber_card H C, hH]
  have hu : (wcPair H q C b).1.card + (wcPair H q C b).2.card = 2^t :=
    (Finset.card_union_of_disjoint hd).symm.trans hs
  have ht' : t = (t - 1) + 1 := by omega
  have hp : 2^t = 2^(t-1) * 2 := by conv_lhs => rw [ht', pow_succ]
  rw [hp] at hu
  constructor <;> omega

private abbrev wcGood {r : ℕ} (t : ℕ) (X : Finset (WCVec r)) :=
  0 ∉ X ∧ X.card = 2 ^ (t - 1)

private abbrev wcCollisions {r : ℕ} (t : ℕ) (J : Finset (WCVec r)) :=
  {XY : Finset (WCVec r) × Finset (WCVec r) //
    wcGood t XY.1 ∧ wcGood t XY.2 ∧ XY.1 ≠ XY.2 ∧
      ∀ a : WCVec r, a ∉ J → wcPrice XY.1 a = wcPrice XY.2 a}

private abbrev wcFlat {r : ℕ} (t : ℕ) (J : Finset (WCVec r)) :=
  ∃ (U : WCSub r) (q : WCVec r), Module.finrank (ZMod 2) U = r - t ∧
    q ∉ U ∧ ∀ a : WCVec r, a ∈ J ↔ a - q ∈ U

private abbrev wcClass {r : ℕ} (t : ℕ) (J : Finset (WCVec r)) :=
  ∀ (X Y : Finset (WCVec r)), (0 : WCVec r) ∉ X → X.card = 2^(t-1) →
    (0 : WCVec r) ∉ Y → Y.card = 2^(t-1) → X ≠ Y →
    (∀ a : WCVec r, a ∉ J → wcPrice X a = wcPrice Y a) →
    ∃ (H : WCSub r) (p q : WCVec r) (b : ZMod 2),
      Module.finrank (ZMod 2) H = t ∧ (∃ h ∈ H, dotProduct q h ≠ 0) ∧
      (∀ x, x ∈ X ↔ x - p ∈ H ∧ dotProduct q x = b) ∧
      (∀ x, x ∈ Y ↔ x - p ∈ H ∧ dotProduct q x ≠ b) ∧
      (∀ a, a ∈ J ↔ ∀ h ∈ H, dotProduct (a - q) h = 0)

private def wcBit (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem wc_bit_inj : Function.Injective wcBit := by
  intro a b h
  cases a <;> cases b <;> simp_all [wcBit]

private theorem wc_bit_surj : Function.Surjective wcBit := by
  intro z
  by_cases h : z = 0
  · exact ⟨false, by simp [wcBit, h]⟩
  · exact ⟨true, by simp [wcBit, wc_one h]⟩

-- For a fixed exceptional flat q + Hᵖ, choose a nonzero coset of H and an orientation.
private noncomputable def wcConstructor {r t : ℕ} (ht : 1 ≤ t) {J : Finset (WCVec r)}
    {H : WCSub r} {q : WCVec r} (hH : Module.finrank (ZMod 2) H = t)
    (hq : ∃ h ∈ H, dotProduct q h ≠ 0) (hJ : ∀ a, a ∈ J ↔ a - q ∈ wcAnn H)
    (Cb : {C : WCVec r ⧸ H // C ≠ 0} × Bool) : wcCollisions t J := by
  let C := Cb.1.1
  let b := wcBit Cb.2
  obtain ⟨hL, hR⟩ := wc_half_cards ht hH hq C b
  have hz : H.mkQ (0 : WCVec r) ≠ C := by simpa using Cb.1.2.symm
  refine ⟨wcPair H q C b, ⟨fun h => hz (wc_mem_left.mp h).1, hL⟩,
    ⟨fun h => hz (wc_mem_right.mp h).1, hR⟩, ?_, ?_⟩
  · intro he
    have hp : 0 < (wcPair H q C b).1.card := by rw [hL]; positivity
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hp
    exact (wc_mem_right.mp (he ▸ hx)).2 (wc_mem_left.mp hx).2
  · intro a ha
    obtain ⟨h, hh, hqh, hah⟩ := wc_translate_exists hq (fun hn => ha ((hJ a).mpr hn))
    exact wc_translate hh hqh hah

private theorem wc_constructor_bijective {r t : ℕ} (ht : 1 ≤ t) {J : Finset (WCVec r)}
    {H : WCSub r} {q : WCVec r} (hH : Module.finrank (ZMod 2) H = t)
    (hq : ∃ h ∈ H, dotProduct q h ≠ 0) (hJ : ∀ a, a ∈ J ↔ a - q ∈ wcAnn H)
    (hclass : wcClass t J) : Function.Bijective (wcConstructor ht hH hq hJ) := by
  constructor
  · intro B D he
    have hle : (wcPair H q B.1.1 (wcBit B.2)).1 = (wcPair H q D.1.1 (wcBit D.2)).1 :=
      congrArg (fun p : wcCollisions t J => p.1.1) he
    have hpos : 0 < (wcPair H q B.1.1 (wcBit B.2)).1.card := by
      rw [(wc_half_cards ht hH hq B.1.1 (wcBit B.2)).1]
      positivity
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    have hpB := wc_mem_left.mp hx
    have hpD := wc_mem_left.mp (hle ▸ hx)
    exact Prod.ext (Subtype.ext (hpB.1.symm.trans hpD.1))
      (wc_bit_inj (hpB.2.symm.trans hpD.2))
  · rintro ⟨⟨X, Y⟩, hX, hY, hXY, hprice⟩
    obtain ⟨H', p, q', b, _, _, hsplitX, hsplitY, hJ'⟩ :=
      hclass X Y hX.1 hX.2 hY.1 hY.2 hXY hprice
    have hJ'' (a) : a ∈ J ↔ a - q' ∈ wcAnn H' := (hJ' a).trans wc_mem_ann.symm
    have he : wcAnn H = wcAnn H' := wc_direction_eq J hJ hJ''
    have hHH' : H = H' := by
      simpa only [wc_ann_ann] using congrArg (fun U : WCSub r => wcAnn U) he
    subst H'
    have hqdiff : q' - q ∈ wcAnn H := (hJ q').mp ((hJ'' q').mpr (by simp))
    have hc : H.mkQ p ≠ 0 := by
      intro he'
      have hz : (0 : WCVec r) - p ∈ H := (wc_mk_eq H 0 p).mp (by simpa using he'.symm)
      by_cases hb : dotProduct q' 0 = b
      · exact hX.1 ((hsplitX 0).mpr ⟨hz, hb⟩)
      · exact hY.1 ((hsplitY 0).mpr ⟨hz, hb⟩)
    obtain ⟨i, hi⟩ := wc_bit_surj (b - dotProduct (q' - q) p)
    have hsplit (x : WCVec r) (hx : x - p ∈ H) :
        dotProduct q x = wcBit i ↔ dotProduct q' x = b := by
      have hd := (wc_mem_ann.mp hqdiff) _ hx
      rw [dotProduct_sub, sub_eq_zero] at hd
      have hh : dotProduct q' x = dotProduct q x + dotProduct (q' - q) p := by
        rw [← hd, sub_dotProduct]
        abel
      rw [hi, hh]
      exact eq_sub_iff_add_eq
    refine ⟨(⟨H.mkQ p, hc⟩, i), Subtype.ext (Prod.ext ?_ ?_)⟩
    · ext x
      change x ∈ (wcPair H q (H.mkQ p) (wcBit i)).1 ↔ x ∈ X
      rw [wc_mem_left, hsplitX, wc_mk_eq]
      exact and_congr_right (hsplit x)
    · ext x
      change x ∈ (wcPair H q (H.mkQ p) (wcBit i)).2 ↔ x ∈ Y
      rw [wc_mem_right, hsplitY, wc_mk_eq]
      exact and_congr_right (fun hx => not_congr (hsplit x hx))

private theorem wc_parameter_card {r t : ℕ} (H : WCSub r)
    (hH : Module.finrank (ZMod 2) H = t) :
    Nat.card ({C : WCVec r ⧸ H // C ≠ 0} × Bool) = 2 * (2^(r-t)-1) := by
  classical
  let : Fintype (WCVec r ⧸ H) := Fintype.ofSurjective H.mkQ H.mkQ_surjective
  have hqrank : Module.finrank (ZMod 2) (WCVec r ⧸ H) = r - t := by
    have h := H.finrank_quotient_add_finrank
    rw [wc_dim, hH] at h
    omega
  rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl (fun C : WCVec r ⧸ H => C = 0), Fintype.card_subtype_eq,
    Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, hqrank]
  simp [Nat.mul_comm]

/-- Count the ordered Walsh-price collisions from their forward classification. -/
theorem walshPriceCount {r t : ℕ} (ht : 1 ≤ t) (htr : t < r) (J : Finset (WCVec r))
    (hclass : wcClass t J) :
    (wcFlat t J → Nat.card (wcCollisions t J) = 2 * (2^(r-t)-1)) ∧
    (¬wcFlat t J → Nat.card (wcCollisions t J) = 0) := by
  constructor
  · rintro ⟨U, q, hU, hqU, hJ⟩
    have hH : Module.finrank (ZMod 2) (wcAnn U) = t := by
      rw [wc_ann_dim, hU]
      omega
    have hJ' : ∀ a, a ∈ J ↔ a - q ∈ wcAnn (wcAnn U) := by
      simpa only [wc_ann_ann] using hJ
    have hq : ∃ h ∈ wcAnn U, dotProduct q h ≠ 0 := by
      by_contra! h
      exact hqU (wc_ann_ann U ▸ wc_mem_ann.mpr h)
    let e := Equiv.ofBijective _ (wc_constructor_bijective ht hH hq hJ' hclass)
    exact (Nat.card_congr e.symm).trans (wc_parameter_card (wcAnn U) hH)
  · intro hf
    let : IsEmpty (wcCollisions t J) := ⟨by
      rintro ⟨⟨X, Y⟩, hX, hY, hXY, hp⟩
      obtain ⟨H, _, q, _, hH, ⟨h, hh, hqh⟩, _, _, hJ⟩ :=
        hclass X Y hX.1 hX.2 hY.1 hY.2 hXY hp
      exact hf ⟨wcAnn H, q, by rw [wc_ann_dim, hH],
        fun hn => hqh ((wc_mem_ann.mp hn) h hh), fun a => (hJ a).trans wc_mem_ann.symm⟩⟩
    exact Nat.card_of_isEmpty

end PEqualNP.Outside.L_meta_60454

theorem PEqualNP.Outside.L_meta_60454 : (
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
  k % 2 = 1 → ∀ r : ℕ, 2*(r+4) ≤ k →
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
          ∀ t : ℕ, 1 ≤ t → t < r → ∀ J : Finset V, J.card ≤ 2^(r-t) →
            let flat := ∃ (U : Submodule F V) (q : V), Module.finrank F U = r-t ∧
              q ∉ U ∧ ∀ a : V, a ∈ J ↔ a-q ∈ U
            let good := fun (X : Finset V) => (0 : V) ∉ X ∧ X.card = 2^(t-1)
            let collisions := Nat.card {p : Finset V × Finset V //
              good p.1 ∧ good p.2 ∧ p.1 ≠ p.2 ∧
                ∀ a : V, a ∉ J → ∀ d : ℕ, (ask p.1 a d ↔ ask p.2 a d)}
            (flat → collisions = 2*(2^(r-t)-1)) ∧ (¬flat → collisions = 0)
) := by
  classical
  intro nonlinear depths fits F K _ _ _ _ k serves odd r hk V ι hinj
  obtain ⟨C, pin, hcard, hC, hpinj, hpin, hS⟩ :=
    PEqualNP.Outside.L_meta_60454.gadgetPrice odd hk ι hinj
  refine ⟨C, pin, hcard, hC, hpinj, hpin, ?_⟩
  intro basis bit hbit ask t ht₀ ht J hJ flat good collisions
  have hreduce := hS (serves basis bit) (fun Y hY => by
    have hcrit := PEqualNP.Outside.L_meta_29768 K k basis bit hbit odd 1 Y hY
    refine hcrit.trans (exists_congr (fun u => exists_congr (fun f => ?_)))
    exact forall_congr' (fun z => forall_congr' (fun _ =>
      PEqualNP.Outside.L_meta_60454.crit (fun i j => f i (z⁻¹ * u j)))))
  have hAsk (X : Finset V) (hX : (0 : V) ∉ X) (a : V) (d : ℕ) :
      ask X a d ↔ (X.filter (fun x => dotProduct a x = 0)).card ≤ d :=
    hreduce X a d hX
  have hprice (X Y : Finset V) (hX : (0 : V) ∉ X) (hY : (0 : V) ∉ Y) (a : V) :
      (∀ d : ℕ, ask X a d ↔ ask Y a d) ↔
        (X.filter (fun x => dotProduct a x = 0)).card =
        (Y.filter (fun x => dotProduct a x = 0)).card := by
    constructor
    · intro h
      exact le_antisymm
        ((hAsk X hX a _).mp ((h _).mpr ((hAsk Y hY a _).mpr le_rfl)))
        ((hAsk Y hY a _).mp ((h _).mp ((hAsk X hX a _).mpr le_rfl)))
    · intro h d
      rw [hAsk X hX a d, hAsk Y hY a d, h]
  let cprice := Nat.card {p : Finset V × Finset V //
    good p.1 ∧ good p.2 ∧ p.1 ≠ p.2 ∧ ∀ a : V, a ∉ J →
      (p.1.filter (fun x => dotProduct a x = 0)).card =
      (p.2.filter (fun x => dotProduct a x = 0)).card}
  have hc : collisions = cprice := by
    apply Nat.card_congr
    refine Equiv.subtypeEquivRight (fun p => ?_)
    constructor <;> rintro ⟨hX, hY, hne, heq⟩ <;> refine ⟨hX, hY, hne, ?_⟩
    · exact fun a ha => (hprice _ _ hX.1 hY.1 a).mp (heq a ha)
    · exact fun a ha => (hprice _ _ hX.1 hY.1 a).mpr (heq a ha)
  rw [hc]
  exact PEqualNP.Outside.L_meta_60454.walshPriceCount ht₀ ht J
    (fun X Y _ hX _ hY hne hp =>
      PEqualNP.Outside.L_meta_60454.walshPriceClass ht₀ ht J X Y hJ hX hY hne hp)

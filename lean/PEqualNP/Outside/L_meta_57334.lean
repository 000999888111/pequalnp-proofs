import Mathlib
import PEqualNP.Defs
import PEqualNP.Outside.L_meta_29768

namespace PEqualNP.Outside.L_meta_57334

open MvPolynomial

private abbrev F := ZMod 2

private abbrev Poly (n : ℕ) := MvPolynomial (Fin n) F

private noncomputable def base {n : ℕ} (p : Poly (n+1)) : Poly n :=
  (finSuccEquiv F n p).coeff 0

private noncomputable def difference {n : ℕ} (p : Poly (n+1)) : Poly n :=
  ∑ j ∈ Finset.range (finSuccEquiv F n p).natDegree, (finSuccEquiv F n p).coeff (j+1)

private theorem base_degree {n d : ℕ} (p : Poly (n+1)) (hp : p.totalDegree ≤ d) :
    (base p).totalDegree ≤ d := by
  by_cases h : base p = 0
  · simp [h]
  · have := totalDegree_coeff_finSuccEquiv_add_le p 0 h
    exact (by simpa only [base, Nat.add_zero] using this : (base p).totalDegree ≤ _).trans hp

private theorem diff_degree {n d : ℕ} (p : Poly (n+1)) (hp : p.totalDegree ≤ d+1) :
    (difference p).totalDegree ≤ d := by
  apply totalDegree_finsetSum_le
  intro j _
  by_cases h : (finSuccEquiv F n p).coeff (j+1) = 0
  · simp [h]
  · have := totalDegree_coeff_finSuccEquiv_add_le p (j+1) h
    omega

private theorem eval_base {n : ℕ} (p : Poly (n+1)) (x : Fin n → F) :
    eval (Fin.cons 0 x) p = eval x (base p) := by
  rw [eval_eq_eval_mv_eval', ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map]
  rfl

private theorem eval_one_slice {n : ℕ} (p : Poly (n+1)) (x : Fin n → F) :
    eval (Fin.cons 1 x) p = eval x (base p) + eval x (difference p) := by
  rw [eval_eq_eval_mv_eval', Polynomial.eval_one_map, ← map_add]
  congr 1
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ']
  simp only [one_pow, mul_one, base, difference, add_comm]

private noncomputable def supportAt {n : ℕ} (p : Poly n) : Finset (Fin n → F) := by
  classical
  exact Finset.univ.filter (fun x => eval x p ≠ 0)

private theorem mem_supportAt {n : ℕ} (p : Poly n) (x : Fin n → F) :
    x ∈ supportAt p ↔ eval x p ≠ 0 := by
  classical
  simp [supportAt]

private theorem split_count (n : ℕ) (P : (Fin (n+1) → F) → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      (Finset.univ.filter (fun x : Fin n → F => P (Fin.cons 0 x))).card +
      (Finset.univ.filter (fun x : Fin n → F => P (Fin.cons 1 x))).card := by
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter]
  let f := fun z : Fin (n+1) → F => if P z then (1 : ℕ) else 0
  change (∑ z, f z) = (∑ x : Fin n → F, f (Fin.cons 0 x)) + (∑ x : Fin n → F, f (Fin.cons 1 x))
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => F)).sum_comp f, Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply]
  rw [show (Finset.univ : Finset F) = {0,1} by decide +kernel]
  simp

private theorem constant_count {n : ℕ} (p : Poly n) (hp : p.totalDegree = 0)
    (hne : ∃ x : Fin n → F, eval x p ≠ 0) : (supportAt p).card = 2^n := by
  classical
  have heq := totalDegree_eq_zero_iff_eq_C.mp hp
  obtain ⟨x,hx⟩ := hne
  have hc : p.coeff 0 ≠ 0 := by
    rwa [heq, eval_C] at hx
  have hs : supportAt p = Finset.univ := by
    ext x
    simp only [mem_supportAt, Finset.mem_univ, iff_true]
    rw [heq, eval_C]
    exact hc
  rw [hs]
  simp

private theorem estimate (n : ℕ) : ∀ (d : ℕ) (p : Poly n), p.totalDegree ≤ d →
    (∃ x : Fin n → F, eval x p ≠ 0) → 2^n ≤ 2^d * (supportAt p).card := by
  classical
  induction n with
  | zero =>
    intro d p _ hp
    obtain ⟨x,hx⟩ := hp
    have pos := Finset.card_pos.mpr ⟨x, (mem_supportAt p x).mpr hx⟩
    exact Nat.mul_pos (by positivity) pos
  | succ n ih =>
    intro d p hp hne
    cases d with
    | zero => rw [constant_count p (Nat.eq_zero_of_le_zero hp) hne, pow_zero, one_mul]
    | succ d =>
      let q := base p
      let r := difference p
      let count0 := Finset.univ.filter (fun x : Fin n → F => eval (Fin.cons 0 x) p ≠ 0)
      let count1 := Finset.univ.filter (fun x : Fin n → F => eval (Fin.cons 1 x) p ≠ 0)
      have hf : (supportAt p).card = count0.card + count1.card := split_count n _
      have h0 : count0 = supportAt q := by
        ext x
        simp [count0, mem_supportAt, q, eval_base]
      by_cases hr : ∃ x : Fin n → F, eval x r ≠ 0
      · have hb := ih d r (diff_degree p hp) hr
        have diff_support : supportAt r ⊆ count0 ∪ count1 := by
          intro x hx
          have hxr := (mem_supportAt r x).mp hx
          by_contra miss
          have hleft : eval (Fin.cons 0 x) p = 0 := by
            by_contra notZero
            exact miss (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,notZero⟩))
          have hright : eval (Fin.cons 1 x) p = 0 := by
            by_contra notZero
            exact miss (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,notZero⟩))
          rw [eval_base] at hleft
          rw [eval_one_slice, hleft, zero_add] at hright
          exact hxr hright
        have hc : (supportAt r).card ≤ (supportAt p).card := by
          rw [hf]
          exact (Finset.card_le_card diff_support).trans (Finset.card_union_le _ _)
        calc
          2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ, Nat.mul_comm]
          _ ≤ 2 * (2 ^ d * (supportAt p).card) :=
            Nat.mul_le_mul_left 2 (hb.trans (Nat.mul_le_mul_left _ hc))
          _ = 2 ^ (d + 1) * (supportAt p).card := by rw [pow_succ]; ring
      · have zero_r (x : Fin n → F) : eval x r = 0 := not_ne_iff.mp (not_exists.mp hr x)
        have h1 : count1 = supportAt q := by
          ext x
          simp only [count1, Finset.mem_filter_univ, mem_supportAt, eval_one_slice]
          change eval x q + eval x r ≠ 0 ↔ eval x q ≠ 0
          rw [zero_r, add_zero]
        obtain ⟨x,hx⟩ := hne
        let z := Fin.tail x
        have hhead : x 0 = 0 ∨ x 0 = 1 := by
          have hz : ∀ b : F, b = 0 ∨ b = 1 := by decide +kernel
          exact hz (x 0)
        have hqn : eval z q ≠ 0 := by
          have he : Fin.cons (x 0) z = x := Fin.cons_self_tail x
          rw [← he] at hx
          rcases hhead with hh | hh
          · simpa only [hh, eval_base] using hx
          · simpa only [hh, eval_one_slice, show eval z (difference p) = 0 from zero_r z, add_zero] using hx
        have hb := ih (d+1) q (base_degree p hp) ⟨z,hqn⟩
        rw [hf, h0, h1, pow_succ, Nat.mul_add]
        omega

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

private theorem zmod2_cases (t : ZMod 2) : t = 0 ∨ t = 1 := by
  revert t
  decide

private theorem invert {s : ℕ} (mf : Finset (Fin s) → ZMod 2) (h0 : mf ∅ = 1)
    (h : ∀ U : Finset (Fin s), ∑ U' ∈ U.powerset, mf U' = 1) :
    ∀ U : Finset (Fin s), U.Nonempty → mf U = 0 := by
  intro U
  induction U using Finset.strongInduction with
  | H U ih =>
    intro hne
    have hU := h U
    have hUe : (∅ : Finset (Fin s)) ≠ U := fun e => Finset.not_nonempty_empty (e ▸ hne)
    rw [Finset.sum_eq_add_of_mem ∅ U (Finset.empty_mem_powerset U)
      (Finset.mem_powerset.mpr (Finset.Subset.refl U)) hUe] at hU
    · rw [h0] at hU
      rcases zmod2_cases (mf U) with e | e
      · exact e
      · rw [e] at hU
        exact absurd hU (by decide)
    · intro c hcU hcne
      exact ih c (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hcU, hcne.2⟩)
        (Finset.nonempty_iff_ne_empty.mpr hcne.1)

private theorem block_det {s : ℕ} (H : Matrix (Fin s × Fin 2) (Fin s × Fin 2) (ZMod 2))
    (hlow : ∀ i j : Fin s × Fin 2, j.1 < i.1 → H i j = 0)
    (hdiag : ∀ a : Fin s,
      (1 + H (a,0) (a,0)) * (1 + H (a,1) (a,1)) + H (a,0) (a,1) * H (a,1) (a,0) = 1)
    (U : Finset (Fin s)) :
    (1 + restr H (U ×ˢ (Finset.univ : Finset (Fin 2)))).det = 1 := by
  have hbt : Matrix.BlockTriangular (1 + restr H (U ×ˢ (Finset.univ : Finset (Fin 2)))) Prod.fst := by
    intro i j hij
    have hne : i ≠ j := fun e => by
      rw [e] at hij
      exact lt_irrefl _ hij
    simp [restr, Matrix.one_apply, hne, hlow i j hij]
  rw [hbt.det_fintype]
  apply Finset.prod_eq_one
  intro a _
  let e : Fin 2 ≃ {i : Fin s × Fin 2 // i.1 = a} :=
    { toFun := fun p => ⟨(a, p), rfl⟩
      invFun := fun i => i.1.2
      left_inv := fun p => rfl
      right_inv := fun i => by
        rcases i with ⟨⟨b, p⟩, rfl⟩
        rfl }
  rw [← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_two]
  have hd := hdiag a
  have h2 : ∀ x y : ZMod 2, x - y = x + y := by decide
  rw [h2]
  by_cases ha : a ∈ U
  · simpa [Matrix.toSquareBlock, Matrix.toSquareBlockProp, Matrix.toBlock, e, restr,
      Matrix.one_apply, ha] using hd
  · simp [Matrix.toSquareBlock, Matrix.toSquareBlockProp, Matrix.toBlock, e, restr,
      Matrix.one_apply, ha]

private theorem lin_poly {d : ℕ} (l : (Fin d → ZMod 2) →ₗ[ZMod 2] ZMod 2) :
    ∃ p : MvPolynomial (Fin d) (ZMod 2), p.totalDegree ≤ 1 ∧ ∀ x, eval x p = l x := by
  refine ⟨∑ t, C (l (fun t' => if t = t' then 1 else 0)) * X t, ?_, ?_⟩
  · apply totalDegree_finsetSum_le
    intro t _
    exact (totalDegree_mul _ _).trans (by simp [totalDegree_C, totalDegree_X])
  · intro x
    rw [LinearMap.pi_apply_eq_sum_univ l x]
    simp [mul_comm]

private theorem deg_one_add {d : ℕ} (p : MvPolynomial (Fin d) (ZMod 2)) (h : p.totalDegree ≤ 1) :
    (1 + p).totalDegree ≤ 1 := by
  refine (totalDegree_add _ _).trans ?_
  simp [h]

private theorem sum_aux (s : ℕ) : ∑ i ∈ Finset.range s, (4 * i + 2) = 2 * s ^ 2 := by
  induction s with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private theorem core {K : Type} [Field K] [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K]
    {s : ℕ} (W : Submodule (ZMod 2) K) (Z : Finset K) (hZW : ∀ z ∈ Z, z⁻¹ ∈ W)
    (u : Fin s × Fin 2 → K) (f : Fin s × Fin 2 → (K →ₗ[ZMod 2] ZMod 2))
    (hcrit : ∀ z ∈ Z, ∃ U : Finset (Fin s), U.Nonempty ∧
      minorSum (fun i j => f i (z⁻¹ * u j)) U ≠ 0) :
    Z.card + 2 ^ (Module.finrank (ZMod 2) W - 2 * s ^ 2) ≤ 2 ^ (Module.finrank (ZMod 2) W) := by
  classical
  generalize hd : Module.finrank (ZMod 2) W = d
  let bW : Module.Basis (Fin d) (ZMod 2) W := (Module.finBasis (ZMod 2) W).reindex (finCongr hd)
  let φ : (Fin d → ZMod 2) →ₗ[ZMod 2] K := W.subtype ∘ₗ bW.equivFun.symm.toLinearMap
  let L : Fin s × Fin 2 → Fin s × Fin 2 → ((Fin d → ZMod 2) →ₗ[ZMod 2] ZMod 2) :=
    fun i j => (f i) ∘ₗ (LinearMap.mulRight (ZMod 2) (u j)) ∘ₗ φ
  have hL : ∀ i j x, L i j x = f i (φ x * u j) := fun i j x => rfl
  choose lp hdeg hev using fun i j => lin_poly (L i j)
  let P : MvPolynomial (Fin d) (ZMod 2) :=
    ∏ a : Fin s, ((∏ b ∈ Finset.Iio a, ∏ p : Fin 2, ∏ q : Fin 2, (1 + lp (a,p) (b,q))) *
      ((1 + lp (a,0) (a,0)) * (1 + lp (a,1) (a,1)) + lp (a,0) (a,1) * lp (a,1) (a,0)))
  have hPev : ∀ x, eval x P =
      ∏ a : Fin s, ((∏ b ∈ Finset.Iio a, ∏ p : Fin 2, ∏ q : Fin 2, (1 + L (a,p) (b,q) x)) *
      ((1 + L (a,0) (a,0) x) * (1 + L (a,1) (a,1) x) + L (a,0) (a,1) x * L (a,1) (a,0) x)) := by
    intro x
    simp only [P, map_prod, map_mul, map_add, map_one, hev]
  have hPdeg : P.totalDegree ≤ 2 * s ^ 2 := by
    refine (totalDegree_finsetProd _ _).trans ?_
    rw [← sum_aux s, ← Fin.sum_univ_eq_sum_range (fun i => 4 * i + 2) s]
    apply Finset.sum_le_sum
    intro a _
    refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ ?_)
    · refine (totalDegree_finsetProd _ _).trans ?_
      have hc : (Finset.Iio a).card = (a : ℕ) := Fin.card_Iio a
      rw [← hc, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_le_sum
      intro b _
      refine (totalDegree_finsetProd _ _).trans ?_
      have h2 : ∀ p : Fin 2, (∏ q : Fin 2, (1 + lp (a,p) (b,q))).totalDegree ≤ 2 := by
        intro p
        refine (totalDegree_finsetProd _ _).trans ?_
        have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 2)))
          (fun q _ => deg_one_add _ (hdeg (a,p) (b,q)))
        simpa using this
      have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 2))) (fun p _ => h2 p)
      simpa using this
    · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · exact (totalDegree_mul _ _).trans
          (Nat.add_le_add (deg_one_add _ (hdeg _ _)) (deg_one_add _ (hdeg _ _)))
      · exact (totalDegree_mul _ _).trans (Nat.add_le_add (hdeg _ _) (hdeg _ _))
  have hP0 : eval 0 P ≠ 0 := by
    rw [hPev]
    simp
  have hsupp := estimate d (2 * s ^ 2) P hPdeg ⟨0, hP0⟩
  have hgood : ∀ x, eval x P ≠ 0 → ∀ U : Finset (Fin s), U.Nonempty →
      minorSum (fun i j => f i (φ x * u j)) U = 0 := by
    intro x hx U hU
    rw [hPev, Finset.prod_ne_zero_iff] at hx
    have hlow : ∀ i j : Fin s × Fin 2, j.1 < i.1 → f i (φ x * u j) = 0 := by
      rintro ⟨a, p⟩ ⟨b, q⟩ hba
      have h1 := (mul_ne_zero_iff.mp (hx a (Finset.mem_univ _))).1
      rw [Finset.prod_ne_zero_iff] at h1
      have h2 := h1 b (Finset.mem_Iio.mpr hba)
      rw [Finset.prod_ne_zero_iff] at h2
      have h3 := h2 p (Finset.mem_univ _)
      rw [Finset.prod_ne_zero_iff] at h3
      have h4 := h3 q (Finset.mem_univ _)
      rcases zmod2_cases (L (a,p) (b,q) x) with e | e
      · exact e
      · rw [e] at h4
        exact absurd (by decide) h4
    have hdiag : ∀ a : Fin s, (1 + f (a,0) (φ x * u (a,0))) * (1 + f (a,1) (φ x * u (a,1))) +
        f (a,0) (φ x * u (a,1)) * f (a,1) (φ x * u (a,0)) = 1 := by
      intro a
      have h1 := (mul_ne_zero_iff.mp (hx a (Finset.mem_univ _))).2
      rcases zmod2_cases ((1 + L (a,0) (a,0) x) * (1 + L (a,1) (a,1) x) +
        L (a,0) (a,1) x * L (a,1) (a,0) x) with e | e
      · exact absurd e h1
      · exact e
    refine invert _ (minorSum_empty _) ?_ U hU
    intro U'
    have hc := compress (fun i j => f i (φ x * u j)) U'
    rw [block_det _ hlow hdiag U'] at hc
    exact hc.symm
  let g : K → (Fin d → ZMod 2) := fun z => if h : z⁻¹ ∈ W then bW.equivFun ⟨z⁻¹, h⟩ else 0
  have hφg : ∀ z ∈ Z, φ (g z) = z⁻¹ := by
    intro z hz
    simp [g, hZW z hz, φ]
  have hinj : Set.InjOn g Z := by
    intro a ha b hb hab
    have := congrArg φ hab
    rw [hφg a ha, hφg b hb] at this
    exact inv_injective this
  have hdisj : Disjoint (Z.image g) (supportAt P) := by
    rw [Finset.disjoint_left]
    intro x hx hxs
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨U, hU, hne⟩ := hcrit z hz
    apply hne
    have := hgood (g z) ((mem_supportAt _ _).mp hxs) U hU
    rwa [hφg z hz] at this
  have hcard : (Z.image g).card + (supportAt P).card ≤ 2 ^ d := by
    rw [← Finset.card_union_of_disjoint hdisj]
    refine (Finset.card_le_univ _).trans (le_of_eq ?_)
    simp [ZMod.card]
  rw [Finset.card_image_of_injOn hinj] at hcard
  have hfin : 2 ^ (d - 2 * s ^ 2) ≤ (supportAt P).card := by
    by_cases hle : 2 * s ^ 2 ≤ d
    · have h2 : 2 ^ d = 2 ^ (2 * s ^ 2) * 2 ^ (d - 2 * s ^ 2) := by
        rw [← pow_add]
        congr 1
        omega
      rw [h2] at hsupp
      exact Nat.le_of_mul_le_mul_left hsupp (by positivity)
    · have h2 : d - 2 * s ^ 2 = 0 := by omega
      rw [h2, pow_zero]
      exact Finset.card_pos.mpr ⟨0, (mem_supportAt _ _).mpr hP0⟩
  omega

private theorem two_self {K : Type} [Field K] [Algebra F K] (y : K) : y + y = 0 := by
  have h : ((1:F) + 1) • y = 0 := by rw [show (1:F) + 1 = 0 by decide, zero_smul]
  rwa [add_smul, one_smul] at h

open Classical in
private theorem card_sub {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K] [Fintype K]
    (U : Submodule F K) :
    (Finset.univ.filter (fun x : K => x ∈ U)).card = 2 ^ Module.finrank F U := by
  classical
  rw [← Fintype.card_subtype]
  have := Module.card_eq_pow_finrank (K := F) (V := U)
  rw [ZMod.card] at this
  convert this

private theorem quot_card {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K]
    (W : Submodule F K) [Fintype (K ⧸ W)] :
    Fintype.card (K ⧸ W) = 2 ^ Module.finrank F (K ⧸ W) := by
  have := Module.card_eq_pow_finrank (K := F) (V := K ⧸ W)
  rwa [ZMod.card] at this

open Classical in
private theorem stepA {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K]
    (Y : Finset K) (D : ℕ) (W : Submodule F K) (hW : ∀ y ∈ Y, y ∉ W)
    (hc : (Y.image W.mkQ).card + 2 ≤ 2 ^ (D+1)) (hD : D < Module.finrank F (K ⧸ W)) :
    ∃ W' : Submodule F K, (∀ y ∈ Y, y ∉ W') ∧ (Y.image W'.mkQ).card + 2 ≤ 2 ^ (D+1) ∧
      Module.finrank F (K ⧸ W') < Module.finrank F (K ⧸ W) := by
  classical
  haveI : Finite (K ⧸ W) := Module.finite_of_finite F
  letI : Fintype (K ⧸ W) := Fintype.ofFinite _
  have hcard := quot_card W
  have hlt : (insert 0 (Y.image W.mkQ)).card < (Finset.univ : Finset (K ⧸ W)).card := by
    rw [Finset.card_univ, hcard]
    have h1 := Finset.card_insert_le (0 : K ⧸ W) (Y.image W.mkQ)
    have h2 : 2 ^ (D+1) ≤ 2 ^ Module.finrank F (K ⧸ W) := Nat.pow_le_pow_right (by norm_num) hD
    omega
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨m, rfl⟩ := W.mkQ_surjective q
  rw [Finset.mem_insert, not_or] at hq
  obtain ⟨hq0, hqY⟩ := hq
  have hmW : m ∉ W := fun h => hq0 ((Submodule.Quotient.mk_eq_zero W).mpr h)
  refine ⟨W ⊔ Submodule.span F {m}, ?_, ?_, ?_⟩
  · intro y hy hyW
    obtain ⟨w, hw, t, ht, rfl⟩ := Submodule.mem_sup.mp hyW
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ht
    rcases zmod2_cases c with rfl | rfl
    · exact hW _ hy (by simpa using hw)
    · apply hqY
      refine Finset.mem_image.mpr ⟨w + (1:F) • m, hy, ?_⟩
      simp only [one_smul, Submodule.mkQ_apply]
      rw [Submodule.Quotient.eq]
      simpa using hw
  · have hle : W ≤ W ⊔ Submodule.span F {m} := le_sup_left
    have himg : Y.image (W ⊔ Submodule.span F {m}).mkQ = (Y.image W.mkQ).image (W.factor hle) := by
      rw [Finset.image_image]
      congr 1
    rw [himg]
    have := Finset.card_image_le (s := Y.image W.mkQ) (f := W.factor hle)
    omega
  · have h1 := Submodule.finrank_quotient_add_finrank W
    have h2 := Submodule.finrank_quotient_add_finrank (W ⊔ Submodule.span F {m})
    have hne : W ≠ W ⊔ Submodule.span F {m} := by
      intro e
      apply hmW
      rw [e]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self m)
    have h3 := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le_sup_left hne)
    omega

open Classical in
private theorem iterA {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K]
    (Y : Finset K) (D : ℕ) : ∀ (n : ℕ) (W : Submodule F K), Module.finrank F (K ⧸ W) ≤ n →
    (∀ y ∈ Y, y ∉ W) → (Y.image W.mkQ).card + 2 ≤ 2 ^ (D+1) →
    ∃ W' : Submodule F K, (∀ y ∈ Y, y ∉ W') ∧ Module.finrank F (K ⧸ W') ≤ D := by
  intro n
  induction n with
  | zero => intro W hn hW _; exact ⟨W, hW, by omega⟩
  | succ n ih =>
    intro W hn hW hc
    by_cases hD : D < Module.finrank F (K ⧸ W)
    · obtain ⟨W', h1, h2, h3⟩ := stepA Y D W hW hc hD
      exact ih W' (by omega) h1 h2
    · exact ⟨W, hW, by omega⟩

private theorem finalA {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K]
    (Y : Finset K) (D : ℕ) (W : Submodule F K) (hW : ∀ y ∈ Y, y ∉ W)
    (hD : Module.finrank F (K ⧸ W) ≤ D) :
    ∃ (r : ℕ) (_ : r ≤ D) (g : Fin r → (K →ₗ[F] F)), ∀ y ∈ Y, ∃ i, g i y ≠ 0 := by
  let b := Module.finBasis F (K ⧸ W)
  refine ⟨_, hD, fun i => b.coord i ∘ₗ W.mkQ, ?_⟩
  intro y hy
  by_contra h
  push_neg at h
  apply hW y hy
  rw [← Submodule.Quotient.mk_eq_zero]
  apply b.repr.injective
  ext i
  simpa [Module.Basis.coord_apply] using h i

private theorem lemA {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K]
    (Y : Finset K) (D : ℕ) (h0 : (0:K) ∉ Y) (hcard : Y.card ≤ 2 ^ (D+1) - 1)
    (hnot : ¬ ∃ U : Submodule F K, Module.finrank F U = D+1 ∧ ∀ y, y ∈ Y ↔ y ≠ 0 ∧ y ∈ U) :
    ∃ (r : ℕ) (_ : r ≤ D) (g : Fin r → (K →ₗ[F] F)), ∀ y ∈ Y, ∃ i, g i y ≠ 0 := by
  classical
  suffices hW0 : ∃ W : Submodule F K, (∀ y ∈ Y, y ∉ W) ∧ (Y.image W.mkQ).card + 2 ≤ 2 ^ (D+1) by
    obtain ⟨W, hW, hc⟩ := hW0
    obtain ⟨W', h1, h2⟩ := iterA Y D _ W le_rfl hW hc
    exact finalA Y D W' h1 h2
  by_cases hsmall : Y.card + 2 ≤ 2 ^ (D+1)
  · refine ⟨⊥, ?_, ?_⟩
    · intro y hy hyb
      rw [Submodule.mem_bot] at hyb
      exact h0 (hyb ▸ hy)
    · have := Finset.card_image_le (s := Y) (f := (⊥ : Submodule F K).mkQ)
      omega
  · have hpos : 1 ≤ 2 ^ (D+1) := Nat.one_le_two_pow
    have hY : Y.card + 1 = 2 ^ (D+1) := by omega
    by_cases hclosed : ∀ y1 ∈ Y, ∀ y2 ∈ Y, y1 ≠ y2 → y1 + y2 ∈ Y
    · exfalso
      apply hnot
      have hU : ∀ x, x ∈ Submodule.span F (Y : Set K) ↔ x = 0 ∨ x ∈ Y := by
        intro x
        constructor
        · intro hx
          induction hx using Submodule.span_induction with
          | mem x h => exact Or.inr h
          | zero => exact Or.inl rfl
          | add x y _ _ hx hy =>
            rcases hx with rfl | hx
            · rw [zero_add]; exact hy
            rcases hy with rfl | hy
            · rw [add_zero]; exact Or.inr hx
            by_cases hxy : x = y
            · rw [hxy, two_self]; exact Or.inl rfl
            · exact Or.inr (hclosed x hx y hy hxy)
          | smul a x _ hx =>
            rcases zmod2_cases a with rfl | rfl
            · rw [zero_smul]; exact Or.inl rfl
            · rw [one_smul]; exact hx
        · rintro (rfl | h)
          · exact Submodule.zero_mem _
          · exact Submodule.subset_span h
      haveI : Finite K := Module.finite_of_finite F
      letI : Fintype K := Fintype.ofFinite K
      have hc := card_sub (Submodule.span F (Y : Set K))
      have hfilt : Finset.univ.filter (fun x => x ∈ Submodule.span F (Y : Set K)) = insert 0 Y := by
        ext x
        simp [hU]
      rw [hfilt, Finset.card_insert_of_notMem h0] at hc
      refine ⟨Submodule.span F (Y : Set K), ?_, ?_⟩
      · have h2 : 2 ^ (D+1) = 2 ^ Module.finrank F (Submodule.span F (Y : Set K)) := by omega
        exact (Nat.pow_right_injective le_rfl h2).symm
      · intro y
        rw [hU]
        constructor
        · intro hy
          exact ⟨fun e => h0 (e ▸ hy), Or.inr hy⟩
        · rintro ⟨hne, h | h⟩
          · exact absurd h hne
          · exact h
    · push_neg at hclosed
      obtain ⟨y1, hy1, y2, hy2, hne, hsum⟩ := hclosed
      refine ⟨Submodule.span F {y1 + y2}, ?_, ?_⟩
      · intro y hy hys
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hys
        rcases zmod2_cases c with rfl | rfl
        · rw [zero_smul] at hy
          exact h0 hy
        · rw [one_smul] at hy
          exact hsum hy
      · have heq : (Submodule.span F {y1+y2}).mkQ y2 = (Submodule.span F {y1+y2}).mkQ y1 := by
          simp only [Submodule.mkQ_apply]
          rw [Submodule.Quotient.eq]
          have hn : -y1 = y1 := (eq_neg_of_add_eq_zero_left (two_self y1)).symm
          rw [sub_eq_add_neg, hn, add_comm]
          exact Submodule.mem_span_singleton_self _
        have himg : Y.image (Submodule.span F {y1+y2}).mkQ =
            (Y.erase y2).image (Submodule.span F {y1+y2}).mkQ := by
          ext q
          simp only [Finset.mem_image, Finset.mem_erase]
          constructor
          · rintro ⟨x, hx, rfl⟩
            by_cases hx2 : x = y2
            · exact ⟨y1, ⟨hne, hy1⟩, by rw [hx2, heq]⟩
            · exact ⟨x, ⟨hx2, hx⟩, rfl⟩
          · rintro ⟨x, ⟨_, hx⟩, rfl⟩
            exact ⟨x, hx, rfl⟩
        rw [himg]
        have := Finset.card_image_le (s := Y.erase y2) (f := (Submodule.span F {y1+y2}).mkQ)
        have := Finset.card_erase_of_mem hy2
        omega

private theorem avoid {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K] [Fintype K]
    (V : Submodule F K) (k n : ℕ) (hK : Fintype.card K = 2 ^ k)
    (hv : (n+1) * Module.finrank F V ≤ k) (u : Fin n → K) :
    ∃ t : K, ∀ w ∈ V, w ≠ 0 → ∀ x : Fin n → K, (∀ j, x j ∈ V) → w * t ≠ ∑ j, x j * u j := by
  classical
  let Vf := Finset.univ.filter (fun x : K => x ∈ V)
  have hVf : Vf.card = 2 ^ Module.finrank F V := card_sub V
  have h0 : (0:K) ∈ Vf := by simp [Vf, V.zero_mem]
  let B := ((Vf.erase 0) ×ˢ (Fintype.piFinset (fun _ : Fin n => Vf))).image
    (fun p => p.1⁻¹ * ∑ j, p.2 j * u j)
  have hB : B.card < (Finset.univ : Finset K).card := by
    rw [Finset.card_univ, hK]
    refine Finset.card_image_le.trans_lt ?_
    rw [Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Finset.card_erase_of_mem h0, hVf]
    have hp : 1 ≤ 2 ^ Module.finrank F V := Nat.one_le_two_pow
    calc (2 ^ Module.finrank F V - 1) * (2 ^ Module.finrank F V) ^ n
        < 2 ^ Module.finrank F V * (2 ^ Module.finrank F V) ^ n :=
          Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = 2 ^ ((n+1) * Module.finrank F V) := by rw [← pow_succ', ← pow_mul, mul_comm]
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hv
  obtain ⟨t, -, ht⟩ := Finset.exists_mem_notMem_of_card_lt_card hB
  refine ⟨t, fun w hw hw0 x hx heq => ht ?_⟩
  refine Finset.mem_image.mpr ⟨(w, x), ?_, ?_⟩
  · simp [Vf, hw, hw0, hx, Fintype.mem_piFinset]
  · simp only
    rw [← heq, ← mul_assoc, inv_mul_cancel₀ hw0, one_mul]

private theorem indep {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K] [Fintype K]
    (V : Submodule F K) (k : ℕ) (hK : Fintype.card K = 2 ^ k) :
    ∀ n : ℕ, n * Module.finrank F V ≤ k → ∃ u : Fin n → K, ∀ x : Fin n → K, (∀ j, x j ∈ V) →
      ∑ j, x j * u j = 0 → ∀ j, x j = 0 := by
  intro n
  induction n with
  | zero => intro _; exact ⟨Fin.elim0, fun x _ _ j => j.elim0⟩
  | succ n ih =>
    intro hn
    obtain ⟨u, hu⟩ := ih (le_trans (Nat.mul_le_mul_right _ (Nat.le_succ n)) hn)
    obtain ⟨t, ht⟩ := avoid V k n hK hn u
    refine ⟨(Fin.snoc u t : Fin (n+1) → K), ?_⟩
    intro x hx hsum
    rw [Fin.sum_univ_castSucc] at hsum
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at hsum
    have hlast : x (Fin.last n) = 0 := by
      by_contra hne
      apply ht (x (Fin.last n)) (hx _) hne (fun j => -(x (Fin.castSucc j))) (fun j => V.neg_mem (hx _))
      simp only [neg_mul, Finset.sum_neg_distrib]
      linear_combination hsum
    rw [hlast, zero_mul, add_zero] at hsum
    have hinit := hu (fun j => x (Fin.castSucc j)) (fun j => hx _) hsum
    intro j
    induction j using Fin.lastCases with
    | last => exact hlast
    | cast j => exact hinit j

private theorem interp {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K]
    (V : Submodule F K) {J : Type} [Fintype J] [DecidableEq J] (u : J → K)
    (hu : ∀ x : J → K, (∀ j, x j ∈ V) → ∑ j, x j * u j = 0 → ∀ j, x j = 0)
    (L : J → J → (K →ₗ[F] F)) :
    ∃ f : J → (K →ₗ[F] F), ∀ w ∈ V, ∀ i j, f i (w * u j) = L i j w := by
  let Φ : (J → V) →ₗ[F] K := ∑ j, (LinearMap.mulRight F (u j)) ∘ₗ V.subtype ∘ₗ LinearMap.proj j
  have hΦ : ∀ x, Φ x = ∑ j, (x j : K) * u j := by
    intro x
    simp [Φ]
  have hker : LinearMap.ker Φ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    funext j
    have := hu (fun j => (x j : K)) (fun j => (x j).2) (by rw [← hΦ]; exact hx) j
    exact Subtype.ext this
  obtain ⟨Ψ, hΨ⟩ := LinearMap.exists_leftInverse_of_injective Φ hker
  refine ⟨fun i => ∑ j, L i j ∘ₗ V.subtype ∘ₗ LinearMap.proj j ∘ₗ Ψ, ?_⟩
  intro w hw i j
  have hsingle : w * u j = Φ (Pi.single j ⟨w, hw⟩) := by
    rw [hΦ, Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      simp [Pi.single_apply, hb]
    · intro h
      exact absurd (Finset.mem_univ j) h
  have hΨΦ : Ψ (Φ (Pi.single j ⟨w, hw⟩)) = Pi.single j ⟨w, hw⟩ := by
    rw [← LinearMap.comp_apply, hΨ, LinearMap.id_apply]
  rw [hsingle]
  rw [LinearMap.sum_apply, Finset.sum_eq_single j]
  · simp [hΨΦ]
  · intro b _ hb
    simp [hΨΦ, Pi.single_apply, hb]
  · intro h
    exact absurd (Finset.mem_univ j) h

private abbrev Idx (s : ℕ) := Σ a : Fin s, (Fin 2 ⊕ (Fin a × Fin 2 × Fin 2))

private theorem card_idx (s : ℕ) : Fintype.card (Idx s) = 2 * s ^ 2 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  rw [← sum_aux s, ← Fin.sum_univ_eq_sum_range (fun i => 4 * i + 2) s]
  apply Finset.sum_congr rfl
  intro i _
  ring

private def upm {R : Type} [Add R] (c : Fin 2 → Fin 2 → R) : Fin 2 → Fin 2 → R :=
  ![![c 0 0, c 0 0 + c 1 0], ![c 0 0 + c 0 1 + c 1 1, c 0 0 + c 1 0 + c 1 1]]

private theorem upm_eval {M : Type} [AddCommGroup M] [Module F M] (c : Fin 2 → Fin 2 → (M →ₗ[F] F))
    (w : M) (r t : Fin 2) : upm c r t w = upm (fun p q => c p q w) r t := by
  fin_cases r <;> fin_cases t <;> simp [upm]

private theorem key4 (c : Fin 2 → Fin 2 → F) (hc : c ≠ 0) :
    (1 - Matrix.of c * Matrix.of (upm c)).det = 0 := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Matrix.of_apply,
    upm]
  have hc' : ¬ (c 0 0 = 0 ∧ c 0 1 = 0 ∧ c 1 0 = 0 ∧ c 1 1 = 0) := by
    rintro ⟨h1, h2, h3, h4⟩
    apply hc
    funext p q
    fin_cases p <;> fin_cases q <;> assumption
  revert hc'
  generalize c 0 0 = a, c 0 1 = b, c 1 0 = d, c 1 1 = e
  revert a b d e
  decide

private def Nmat {s : ℕ} (v : Idx s → F) : Matrix (Fin s × Fin 2) (Fin s × Fin 2) F := fun i j =>
  if i = j then v ⟨i.1, Sum.inl i.2⟩
  else if h : j.1.val < i.1.val then v ⟨i.1, Sum.inr (⟨j.1.val, h⟩, i.2, j.2)⟩
  else if h' : i.1.val < j.1.val then upm (fun p q => v ⟨j.1, Sum.inr (⟨i.1.val, h'⟩, p, q)⟩) i.2 j.2
  else 0

private noncomputable def Lmap {M : Type} [AddCommGroup M] [Module F M] {s : ℕ}
    (x : Idx s → (M →ₗ[F] F)) (i j : Fin s × Fin 2) : M →ₗ[F] F :=
  if i = j then x ⟨i.1, Sum.inl i.2⟩
  else if h : j.1.val < i.1.val then x ⟨i.1, Sum.inr (⟨j.1.val, h⟩, i.2, j.2)⟩
  else if h' : i.1.val < j.1.val then upm (fun p q => x ⟨j.1, Sum.inr (⟨i.1.val, h'⟩, p, q)⟩) i.2 j.2
  else 0

private theorem Lmap_eval {M : Type} [AddCommGroup M] [Module F M] {s : ℕ}
    (x : Idx s → (M →ₗ[F] F)) (w : M) (i j : Fin s × Fin 2) :
    Lmap x i j w = Nmat (fun t => x t w) i j := by
  unfold Lmap Nmat
  split_ifs <;> simp [upm_eval]

private theorem det_restr {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (H : Matrix ι ι F) (R : Finset ι) (e : κ → ι) (he : Function.Injective e)
    (hR : ∀ i, i ∈ R ↔ ∃ x, e x = i) :
    (1 + restr H R).det =
      (Matrix.of (fun x y => (if x = y then (1:F) else 0) + H (e x) (e y))).det := by
  rw [Matrix.twoBlockTriangular_det _ (fun i => i ∉ R)]
  · have h1 : Matrix.toSquareBlockProp (1 + restr H R) (fun i => i ∉ R) = 1 := by
      ext i j
      simp [Matrix.toSquareBlockProp, Matrix.toBlock, restr, j.2, Matrix.one_apply, Subtype.ext_iff]
    rw [h1, Matrix.det_one, one_mul]
    obtain ⟨eq, heq⟩ : ∃ eq : κ ≃ {i // ¬ i ∉ R}, ∀ x, (eq x : ι) = e x :=
      ⟨Equiv.ofBijective (fun x => ⟨e x, by simp [hR]⟩)
        ⟨fun a b h => he (congrArg Subtype.val h), fun i => by
          obtain ⟨x, hx⟩ := (hR i.1).mp (not_not.mp i.2)
          exact ⟨x, Subtype.ext hx⟩⟩, fun x => rfl⟩
    rw [← Matrix.det_submatrix_equiv_self eq]
    congr 1
    ext x y
    simp [Matrix.toSquareBlockProp, Matrix.toBlock, restr, heq, Matrix.one_apply, he.eq_iff, hR,
      Subtype.ext_iff]
  · intro i hi j hj
    simp only [not_not] at hi
    have hne : i ≠ j := fun h => hj (h ▸ hi)
    simp [restr, hj, Matrix.one_apply, hne]

private theorem good {s : ℕ} (v : Idx s → F) (hv : ∃ t, v t ≠ 0) :
    ∃ U : Finset (Fin s), U.Nonempty ∧ minorSum (Nmat v) U ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  have hdet : ∀ U, (1 + restr (Nmat v) (U ×ˢ (Finset.univ : Finset (Fin 2)))).det = 1 := by
    intro U
    rw [compress, Finset.sum_eq_single ∅]
    · exact minorSum_empty _
    · intro U' _ hne
      exact hcon U' (Finset.nonempty_iff_ne_empty.mpr hne)
    · intro h
      exact absurd (Finset.empty_mem_powerset U) h
  by_cases hd : ∃ a p, v ⟨a, Sum.inl p⟩ ≠ 0
  · obtain ⟨a, p, hap⟩ := hd
    have h1 := hdet {a}
    rw [det_restr _ _ (fun p : Fin 2 => (a, p)) (fun p q h => (Prod.ext_iff.mp h).2)
      (fun i => by simp [Prod.ext_iff, eq_comm])] at h1
    rw [Matrix.det_fin_two] at h1
    have hv1 : v ⟨a, Sum.inl p⟩ = 1 := by
      rcases zmod2_cases (v ⟨a, Sum.inl p⟩) with e | e
      · exact absurd e hap
      · exact e
    simp [Nmat] at h1
    revert h1
    fin_cases p
    · simp only [Fin.zero_eta] at hv1
      rw [hv1]
      generalize v ⟨a, Sum.inl 1⟩ = y
      revert y
      decide
    · simp only [Fin.mk_one] at hv1
      rw [hv1]
      generalize v ⟨a, Sum.inl 0⟩ = y
      revert y
      decide
  · push_neg at hd
    obtain ⟨⟨a, t⟩, ht⟩ := hv
    rcases t with p | ⟨b, p, q⟩
    · exact ht (hd a p)
    · let b' : Fin s := ⟨b.val, b.2.trans a.2⟩
      have hba : b'.val < a.val := b.2
      have hne : b' ≠ a := fun e => by
        have := congrArg Fin.val e
        omega
      have hlt : b' < a := hba
      have hnlt : ¬ a < b' := fun h => absurd h (lt_asymm hlt)
      let e : Fin 2 ⊕ Fin 2 → Fin s × Fin 2 := Sum.elim (fun r => (b', r)) (fun r => (a, r))
      have he : Function.Injective e := by
        rintro (r | r) (r' | r') h <;> simp only [e, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at h
        · rw [h.2]
        · exact absurd h.1 hne
        · exact absurd h.1.symm hne
        · rw [h.2]
      have hR : ∀ i, i ∈ ({b', a} : Finset (Fin s)) ×ˢ (Finset.univ : Finset (Fin 2)) ↔
          ∃ x, e x = i := by
        rintro ⟨c, r⟩
        simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ,
          and_true]
        constructor
        · rintro (rfl | rfl)
          · exact ⟨Sum.inl r, rfl⟩
          · exact ⟨Sum.inr r, rfl⟩
        · rintro ⟨x | x, hx⟩
          · simp only [e, Sum.elim_inl, Prod.mk.injEq] at hx
            exact Or.inl hx.1.symm
          · simp only [e, Sum.elim_inr, Prod.mk.injEq] at hx
            exact Or.inr hx.1.symm
      let c : Fin 2 → Fin 2 → F := fun p q => v ⟨a, Sum.inr (b, p, q)⟩
      have hc : c ≠ 0 := by
        intro h
        apply ht
        have := congrFun (congrFun h p) q
        simpa [c] using this
      have h1 := hdet {b', a}
      rw [det_restr _ _ e he hR] at h1
      have hm : Matrix.of (fun x y => (if x = y then (1:F) else 0) + Nmat v (e x) (e y)) =
          Matrix.fromBlocks 1 (Matrix.of (upm c)) (Matrix.of c) 1 := by
        ext x y
        rcases x with r | r <;> rcases y with r' | r'
        · simp [e, Nmat, hd, Matrix.one_apply]
        · (simp [e, Nmat, hne, Ne.symm hne, c, hlt, hnlt]) <;> rfl
        · (simp [e, Nmat, hne, Ne.symm hne, c, hlt, hnlt]) <;> rfl
        · simp [e, Nmat, hd, Matrix.one_apply]
      rw [hm, Matrix.det_fromBlocks_one₁₁] at h1
      rw [key4 c hc] at h1
      exact absurd h1 (by decide)

private theorem memY {K : Type} [Field K] [DecidableEq K] (Z : Finset K) (y : K) :
    y ∈ Z.image (fun z => z⁻¹) ↔ y⁻¹ ∈ Z := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa using hz
  · intro h
    exact ⟨y⁻¹, h, inv_inv y⟩

private theorem finish {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K]
    (k : ℕ) (basis : Module.Basis (Fin k) F K) (s : ℕ) (Z : Finset K) (hZ : (0:K) ∉ Z)
    (hV : 2 * s * Module.finrank F (Submodule.span F (Set.image (fun z : K => z⁻¹) (↑Z : Set K))) ≤ k)
    (hcard : Z.card ≤ 2 ^ (2 * s ^ 2 + 1) - 1) :
    (¬ (∃ (u : Fin s × Fin 2 → K) (f : Fin s × Fin 2 → (K →ₗ[F] F)), ∀ z ∈ Z,
        ∃ U : Finset (Fin s), U.Nonempty ∧ minorSum (fun i j => f i (z⁻¹ * u j)) U ≠ 0)) ↔
      ∃ U : Submodule F K, Module.finrank F U = 2 * s ^ 2 + 1 ∧
        ∀ z : K, z ∈ Z ↔ z ≠ 0 ∧ z⁻¹ ∈ U := by
  classical
  haveI : Finite K := Module.finite_of_finite F
  letI : Fintype K := Fintype.ofFinite K
  let Y := Z.image (fun z : K => z⁻¹)
  have hYc : Y.card = Z.card := Finset.card_image_of_injective _ inv_injective
  constructor
  · intro hns
    by_contra hnot
    apply hns
    have h0 : (0:K) ∉ Y := by
      rw [memY, inv_zero]
      exact hZ
    have hnotY : ¬ ∃ U : Submodule F K, Module.finrank F U = 2 * s ^ 2 + 1 ∧
        ∀ y, y ∈ Y ↔ y ≠ 0 ∧ y ∈ U := by
      rintro ⟨U, hU, hYU⟩
      apply hnot
      refine ⟨U, hU, fun z => ?_⟩
      have := hYU z⁻¹
      rw [memY, inv_inv, ne_eq, inv_eq_zero] at this
      exact this
    obtain ⟨r, hr, g, hg⟩ := lemA Y (2 * s ^ 2) h0 (by rw [hYc]; exact hcard) hnotY
    let eI : Idx s ≃ Fin (2 * s ^ 2) := Fintype.equivFinOfCardEq (card_idx s)
    let x : Idx s → (K →ₗ[F] F) := fun t => if h : (eI t).val < r then g ⟨(eI t).val, h⟩ else 0
    have hK : Fintype.card K = 2 ^ k := by
      rw [Module.card_fintype basis]
      simp [ZMod.card]
    obtain ⟨u0, hu0⟩ := indep _ k hK (s * 2) (by rw [show s * 2 = 2 * s by ring]; exact hV)
    let u : Fin s × Fin 2 → K := fun j => u0 (finProdFinEquiv j)
    have hu : ∀ w : Fin s × Fin 2 → K,
        (∀ j, w j ∈ Submodule.span F (Set.image (fun z : K => z⁻¹) (↑Z : Set K))) →
        ∑ j, w j * u j = 0 → ∀ j, w j = 0 := by
      intro w hw hsum j
      have h2 := hu0 (fun i => w (finProdFinEquiv.symm i)) (fun i => hw _) (by
        rw [← hsum, ← Equiv.sum_comp finProdFinEquiv]
        simp [u])
      have := h2 (finProdFinEquiv j)
      simpa using this
    obtain ⟨f, hf⟩ := interp _ u hu (Lmap x)
    refine ⟨u, f, fun z hz => ?_⟩
    have hw : z⁻¹ ∈ Submodule.span F (Set.image (fun z : K => z⁻¹) (↑Z : Set K)) :=
      Submodule.subset_span ⟨z, hz, rfl⟩
    have hmat : (fun i j => f i (z⁻¹ * u j)) = Nmat (fun t => x t z⁻¹) := by
      funext i j
      rw [hf _ hw, Lmap_eval]
    rw [hmat]
    apply good
    obtain ⟨i, hi⟩ := hg z⁻¹ (Finset.mem_image_of_mem _ hz)
    refine ⟨eI.symm ⟨i.val, lt_of_lt_of_le i.2 hr⟩, ?_⟩
    simpa [x] using hi
  · rintro ⟨U, hU, hZU⟩ ⟨u, f, hcrit⟩
    have hc := core U Z (fun z hz => ((hZU z).mp hz).2) u f hcrit
    rw [hU] at hc
    have hY : Finset.univ.filter (fun x : K => x ∈ U) = insert 0 Y := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      rw [memY, hZU, ne_eq, inv_eq_zero, inv_inv]
      constructor
      · intro h
        by_cases hy : y = 0
        · exact Or.inl hy
        · exact Or.inr ⟨hy, h⟩
      · rintro (rfl | ⟨_, h⟩)
        · exact U.zero_mem
        · exact h
    have h0 : (0:K) ∉ Y := by
      rw [memY, inv_zero]
      exact hZ
    have hcs := card_sub U
    rw [hY, Finset.card_insert_of_notMem h0, hYc, hU] at hcs
    have h3 : 2 * s ^ 2 + 1 - 2 * s ^ 2 = 1 := by omega
    rw [h3] at hc
    omega

end PEqualNP.Outside.L_meta_57334

theorem PEqualNP.Outside.L_meta_57334 : (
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
∀ (K : Type) [Field K] [Algebra F K] [FiniteDimensional F K]
    (k : ℕ) (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F), bit ≠ 0 →
  let n := k+1
  let point : Fin n → K := Fin.cases 0 basis
  let mult := fun (z : K) (x y : Fin n) => decide (bit (z * point x * point y) ≠ 0)
  let residual := fun {g : ℕ} (T : Fin g → Fin n → Fin n → Bool) (S : Finset (Fin g))
      (z : K) (x y : Fin n) => xor (mult z x y) (((S.filter (fun i => T i x y)).card % 2) == 1)
  let serves := fun (s : ℕ) (Z : Finset K) =>
    ∃ (p : ℕ) (T : Fin p → Fin n → Fin n → Bool),
      fits n n p T s ∧ ∀ z ∈ Z, ∃ S : Finset (Fin p),
        fits n n 1 (fun _ => residual T S z) (k/2)

  k % 2 = 1 → ∀ (s : ℕ) (Z : Finset K), (0 : K) ∉ Z →
    let D := 2 * s^2
    let V := Submodule.span F (Set.image (fun z : K => z⁻¹) (↑Z : Set K))
    2*s * Module.finrank F V ≤ k → Z.card ≤ 2^(D+1)-1 →
      (¬ serves s Z ↔ ∃ U : Submodule F K, Module.finrank F U = D+1 ∧
        ∀ z : K, z ∈ Z ↔ z ≠ 0 ∧ z⁻¹ ∈ U)
) := by
  intro nonlinear depths fits F K _ _ _ k basis bit hbit n point mult residual serves odd s Z hZ D V hV hcard
  have key := PEqualNP.Outside.L_meta_29768 K k basis bit hbit odd s Z hZ
  exact (not_congr key).trans (PEqualNP.Outside.L_meta_57334.finish k basis s Z hZ hV hcard)

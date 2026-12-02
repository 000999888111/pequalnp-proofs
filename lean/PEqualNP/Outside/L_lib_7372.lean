import Mathlib

namespace PEqualNP.Outside.L_lib_7372_aux

open Matrix Polynomial

noncomputable def constMat {R : Type*} [CommRing R] {i j : Type*}
    (A : Matrix i j R) : Matrix i j (Polynomial R) := A.map (fun x => C x)

noncomputable def perturb {R : Type*} [CommRing R] {m : ℕ}
    (e : Fin m → Fin m → Prop) [DecidableRel e] : Matrix (Fin m) (Fin m) (Polynomial R) :=
  Matrix.of fun i j => if e i j then X else 0

noncomputable def blockPoly {R : Type*} [CommRing R] {m : ℕ}
    (M S : Matrix (Fin m) (Fin m) R) (e : Fin m → Fin m → Prop) [DecidableRel e] :
    Polynomial R := det (fromBlocks (constMat M) (constMat S) (perturb e) (constMat Mᵀ))

noncomputable def entries {R : Type*} [CommRing R] {m : ℕ}
    (M S : Matrix (Fin m) (Fin m) R) : Matrix (Fin m) (Fin m) R :=
  M.adjugate * S * M.adjugateᵀ

noncomputable def single {R : Type*} [CommRing R] {m : ℕ}
    (M S : Matrix (Fin m) (Fin m) R) (a : Fin m) : Polynomial R :=
  blockPoly M S (fun i j => i = a ∧ j = a)

noncomputable def double {R : Type*} [CommRing R] {m : ℕ}
    (M S : Matrix (Fin m) (Fin m) R) (a b : Fin m) : Polynomial R :=
  blockPoly M S (fun i j => (i = a ∧ j = b) ∨ (i = b ∧ j = a))

lemma constMat_map {R T : Type*} [CommRing R] [CommRing T] {i j : Type*}
    (f : R →+* T) (M : Matrix i j R) :
    (constMat M).map (Polynomial.mapRingHom f) = constMat (M.map f) := by
  ext a b
  simp [constMat]

lemma blockPoly_map {R T : Type*} [CommRing R] [CommRing T] {m : ℕ}
    (f : R →+* T) (M S : Matrix (Fin m) (Fin m) R) (e : Fin m → Fin m → Prop)
    [DecidableRel e] :
    (blockPoly M S e).map f = blockPoly (M.map f) (S.map f) e := by
  unfold blockPoly
  change Polynomial.mapRingHom f (det _) = _
  rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.fromBlocks_map]
  simp only [constMat_map]
  congr 2
  apply Matrix.ext
  intro i j
  by_cases h : e i j <;> simp [perturb, h]

lemma entries_map {R T : Type*} [CommRing R] [CommRing T] {m : ℕ}
    (f : R →+* T) (M S : Matrix (Fin m) (Fin m) R) :
    (entries M S).map f = entries (M.map f) (S.map f) := by
  have ha : M.adjugate.map f = (M.map f).adjugate := RingHom.map_adjugate f M
  have hat : M.adjugateᵀ.map f = (M.map f).adjugateᵀ := congrArg Matrix.transpose ha
  simp only [entries, Matrix.map_mul, ha, hat]

lemma single_map {R T : Type*} [CommRing R] [CommRing T] {m : ℕ}
    (f : R →+* T) (M S : Matrix (Fin m) (Fin m) R) (a : Fin m) :
    (single M S a).map f = single (M.map f) (S.map f) a :=
  blockPoly_map f M S _

lemma double_map {R T : Type*} [CommRing R] [CommRing T] {m : ℕ}
    (f : R →+* T) (M S : Matrix (Fin m) (Fin m) R) (a b : Fin m) :
    (double M S a b).map f = double (M.map f) (S.map f) a b :=
  blockPoly_map f M S _

lemma entries_apply_map {R T : Type*} [CommRing R] [CommRing T] {m : ℕ}
    (f : R →+* T) (M S : Matrix (Fin m) (Fin m) R) (a b : Fin m) :
    f (entries M S a b) = entries (M.map f) (S.map f) a b :=
  congrArg (fun A => A a b) (entries_map f M S)

noncomputable def linRhs {R : Type*} [CommRing R] {m : ℕ}
    (M S : Matrix (Fin m) (Fin m) R) (a : Fin m) : Polynomial R :=
  C (M.det * M.det) - C (entries M S a a) * X

noncomputable def quadRhs {R : Type*} [CommRing R] {m : ℕ}
    (M S : Matrix (Fin m) (Fin m) R) (a b : Fin m) : Polynomial R :=
  C (M.det * M.det) - C (entries M S a b + entries M S b a) * X +
    C ((double M S a b).coeff 2) * X ^ 2

noncomputable def quadLeft {R : Type*} [CommRing R] {m : ℕ}
    (M S : Matrix (Fin m) (Fin m) R) (a b : Fin m) : R :=
  (M.det * M.det) * (double M S a b).coeff 2

noncomputable def quadRight {R : Type*} [CommRing R] {m : ℕ}
    (M S : Matrix (Fin m) (Fin m) R) (a b : Fin m) : R :=
  entries M S a b * entries M S b a - entries M S a a * entries M S b b

lemma linRhs_map {R T : Type*} [CommRing R] [CommRing T] {m : ℕ}
    (f : R →+* T) (M S : Matrix (Fin m) (Fin m) R) (a : Fin m) :
    (linRhs M S a).map f = linRhs (M.map f) (S.map f) a := by
  have hm : f M.det = (M.map f).det := RingHom.map_det f M
  unfold linRhs
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
    map_mul]
  rw [hm, entries_apply_map f M S a a]

lemma double_coeff_map {R T : Type*} [CommRing R] [CommRing T] {m : ℕ}
    (f : R →+* T) (M S : Matrix (Fin m) (Fin m) R) (a b : Fin m) :
    f ((double M S a b).coeff 2) = (double (M.map f) (S.map f) a b).coeff 2 := by
  rw [← Polynomial.coeff_map, double_map]

lemma quadRhs_map {R T : Type*} [CommRing R] [CommRing T] {m : ℕ}
    (f : R →+* T) (M S : Matrix (Fin m) (Fin m) R) (a b : Fin m) :
    (quadRhs M S a b).map f = quadRhs (M.map f) (S.map f) a b := by
  have hm : f M.det = (M.map f).det := RingHom.map_det f M
  unfold quadRhs
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_X, Polynomial.map_pow, map_mul, map_add]
  rw [hm, entries_apply_map f M S a b, entries_apply_map f M S b a, double_coeff_map]

lemma quadLeft_map {R T : Type*} [CommRing R] [CommRing T] {m : ℕ}
    (f : R →+* T) (M S : Matrix (Fin m) (Fin m) R) (a b : Fin m) :
    f (quadLeft M S a b) = quadLeft (M.map f) (S.map f) a b := by
  have hm : f M.det = (M.map f).det := RingHom.map_det f M
  simp [quadLeft, hm, double_coeff_map]

lemma quadRight_map {R T : Type*} [CommRing R] [CommRing T] {m : ℕ}
    (f : R →+* T) (M S : Matrix (Fin m) (Fin m) R) (a b : Fin m) :
    f (quadRight M S a b) = quadRight (M.map f) (S.map f) a b := by
  simp [quadRight, entries_apply_map]

abbrev UBase (m : ℕ) := MvPolynomial (Bool × (Fin m × Fin m)) ℤ

noncomputable def generic (m : ℕ) (b : Bool) : Matrix (Fin m) (Fin m) (UBase m) :=
  Matrix.of fun i j => MvPolynomial.X (b, (i,j))

noncomputable def specialize {R : Type*} [CommRing R] {m : ℕ}
    (M S : Matrix (Fin m) (Fin m) R) : UBase m →+* R :=
  MvPolynomial.eval₂Hom (Int.castRingHom R) (fun p => (if p.1 then S else M) p.2.1 p.2.2)

lemma map_generic {R : Type*} [CommRing R] {m : ℕ}
    (M S : Matrix (Fin m) (Fin m) R) (b : Bool) :
    (generic m b).map (specialize M S) = if b then S else M := by
  ext i j
  simp [generic, specialize]

lemma generic_det_ne_zero (m : ℕ) : (generic m false).det ≠ 0 := by
  intro h
  let f := specialize (1 : Matrix (Fin m) (Fin m) ℤ) 0
  have hg : f (generic m false).det = 1 := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
    change ((generic m false).map (specialize (1 : Matrix (Fin m) (Fin m) ℤ) 0)).det = 1
    rw [map_generic]
    simp
  rw [h, map_zero] at hg
  exact zero_ne_one hg

lemma all_formulae {R : Type*} [CommRing R] {m : ℕ}
    (M S : Matrix (Fin m) (Fin m) R) (a b : Fin m)
    (hfield : ∀ (K : Type) [Field K] (N T : Matrix (Fin m) (Fin m) K),
      N.det ≠ 0 →
      single N T a = linRhs N T a ∧
      (a ≠ b → double N T a b = quadRhs N T a b ∧
        quadLeft N T a b = quadRight N T a b)) :
    single M S a = linRhs M S a ∧
      (a ≠ b → double M S a b = quadRhs M S a b ∧
        quadLeft M S a b = quadRight M S a b) := by
  let N := generic m false
  let T := generic m true
  let K := FractionRing (UBase m)
  let f : UBase m →+* K := algebraMap _ _
  let g := specialize M S
  have hf : Function.Injective f := IsFractionRing.injective _ _
  have hfp : Function.Injective (Polynomial.map f) := Polynomial.map_injective f hf
  have hn : (N.map f).det ≠ 0 := by
    have hm' : f N.det = (N.map f).det := RingHom.map_det f N
    rw [← hm']
    exact fun h => generic_det_ne_zero m (hf (h.trans (map_zero f).symm))
  have hm : N.map g = M := map_generic M S false
  have hs : T.map g = S := map_generic M S true
  rcases hfield K (N.map f) (T.map f) hn with ⟨h1, h2⟩
  have e1 : single N T a = linRhs N T a := hfp (by simpa only [single_map, linRhs_map] using h1)
  refine ⟨?_, fun hab => ?_⟩
  · simpa only [single_map, linRhs_map, hm, hs] using congrArg (Polynomial.map g) e1
  · rcases h2 hab with ⟨h21, h22⟩
    have e21 : double N T a b = quadRhs N T a b := hfp (by simpa only [double_map, quadRhs_map] using h21)
    have e22 : quadLeft N T a b = quadRight N T a b := hf (by simpa only [quadLeft_map, quadRight_map] using h22)
    exact ⟨by simpa only [double_map, quadRhs_map, hm, hs] using congrArg (Polynomial.map g) e21,
      by simpa only [quadLeft_map, quadRight_map, hm, hs] using congrArg g e22⟩

def selector {R : Type*} [CommRing R] {m k : ℕ} (s : Fin k → Fin m) :
    Matrix (Fin k) (Fin m) R := Matrix.of fun i j => if j = s i then 1 else 0

lemma selector_compress {R : Type*} [CommRing R] {m k : ℕ} (Z : Matrix (Fin m) (Fin m) R)
    (s t : Fin k → Fin m) :
    selector (R := R) s * Z * Matrix.transpose (selector (R := R) t) = Z.submatrix s t := by
  have h : ∀ i j, (selector (R := R) s * Z) i j = Z (s i) j := by
    intro i j
    simp [Matrix.mul_apply, selector, ite_mul]
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply]
  simp only [h]
  simp [selector, mul_ite]

lemma selector_product_one {R : Type*} [CommRing R] {m : ℕ} (a : Fin m) :
    ((X : Polynomial R) • Matrix.transpose (selector (R := Polynomial R) (fun _ : Fin 1 => a))) *
      selector (R := Polynomial R) (fun _ => a) =
      Matrix.of (fun i j => if i = a ∧ j = a then X else 0) := by
  apply Matrix.ext
  intro i j
  change (∑ _k : Fin 1, (X : Polynomial R) * (if i = a then 1 else 0) *
    (if j = a then 1 else 0)) = if i = a ∧ j = a then X else 0
  rw [Fin.sum_univ_one]
  by_cases hi : i = a <;> by_cases hj : j = a <;> simp [hi, hj]

lemma selector_product_two {R : Type*} [CommRing R] {m : ℕ} (a b : Fin m) (hab : a ≠ b) :
    ((X : Polynomial R) • Matrix.transpose (selector (R := Polynomial R) ![b,a])) *
      selector (R := Polynomial R) ![a,b] =
      Matrix.of (fun i j => if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then X else 0) := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.transpose_apply, selector,
    Matrix.of_apply, Fin.sum_univ_two, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  by_cases hia : i = a <;> by_cases hib : i = b <;>
    by_cases hja : j = a <;> by_cases hjb : j = b <;>
    simp_all

private theorem schurReduction {T n k : Type*} [CommRing T] [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] (M S : Matrix n n T) (U : Matrix n k T)
    (V : Matrix k n T) (hp : IsUnit M.det) :
    let Z := M.adjugate * S * M.adjugate.transpose
    (Matrix.fromBlocks M S (U * V) M.transpose).det =
      M.det ^ 2 * (1 - ((↑(hp.unit⁻¹) : T) ^ 2) • (V * Z * U)).det := by
  dsimp only
  let := M.invertibleOfIsUnitDet hp
  have hpT := M.isUnit_det_transpose hp
  have hfac : M.transpose - (U * V) * M⁻¹ * S =
      M.transpose * (1 - (M.transpose⁻¹ * U) * (V * M⁻¹ * S)) := by
    rw [Matrix.mul_sub, Matrix.mul_one]
    simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hpT]
  have hscale : (V * M⁻¹ * S) * (M.transpose⁻¹ * U) =
      ((↑(hp.unit⁻¹) : T) ^ 2) • (V * (M.adjugate * S * M.adjugate.transpose) * U) := by
    simp only [← Matrix.transpose_nonsing_inv, M.nonsing_inv_apply hp, Matrix.transpose_smul,
      Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_two]
  rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv, hfac, Matrix.det_mul,
    Matrix.det_transpose, ← mul_assoc, ← pow_two, Matrix.det_one_sub_mul_comm, hscale]

lemma lowRankPoly {K : Type*} [Field K] {m k : ℕ}
    (M S : Matrix (Fin m) (Fin m) K) (hp : M.det ≠ 0)
    (s t : Fin k → Fin m) (e : Fin m → Fin m → Prop) [DecidableRel e]
    (he : ((X : Polynomial K) • Matrix.transpose (selector (R := Polynomial K) t)) *
      selector (R := Polynomial K) s = perturb e) :
    blockPoly M S e = C (M.det ^ 2) *
      det (1 - (C (M.det⁻¹ ^ 2) * X) • (constMat (entries M S)).submatrix s t) := by
  have hd : (constMat M).det = C M.det :=
    (RingHom.map_det (Polynomial.C : K →+* Polynomial K) M).symm
  have hpC : IsUnit (constMat M).det := by
    rw [hd]
    exact (isUnit_iff_ne_zero.mpr hp).map (Polynomial.C : K →+* Polynomial K)
  have hu : (↑(hpC.unit⁻¹) : Polynomial K) = C M.det⁻¹ := by
    apply mul_left_cancel₀ hpC.ne_zero
    calc
      (constMat M).det * ↑(hpC.unit⁻¹) = 1 := by
        simpa only [hpC.unit_spec] using hpC.unit.mul_inv
      _ = (constMat M).det * C M.det⁻¹ := by
        rw [hd, ← map_mul, mul_inv_cancel₀ hp, map_one]
  have hz : (constMat M).adjugate * constMat S * (constMat M).adjugateᵀ =
      constMat (entries M S) := (entries_map (Polynomial.C : K →+* Polynomial K) M S).symm
  unfold blockPoly
  rw [← he]
  change (fromBlocks (constMat M) (constMat S) _ (constMat M)ᵀ).det = _
  rw [schurReduction (constMat M) (constMat S) _ _ hpC, hu, hd, hz,
    Matrix.mul_smul, selector_compress, smul_smul]
  simp only [map_pow]

lemma fieldFormulae (K : Type) [Field K] {m : ℕ}
    (M S : Matrix (Fin m) (Fin m) K) (a b : Fin m) (hp : M.det ≠ 0) :
    single M S a = linRhs M S a ∧
      (a ≠ b → double M S a b = quadRhs M S a b ∧
        quadLeft M S a b = quadRight M S a b) := by
  let d := M.det ^ 2
  let r := M.det⁻¹ ^ 2
  let z := entries M S
  have hdr : d * r = 1 := by
    dsimp [d, r]
    rw [← mul_pow, mul_inv_cancel₀ hp, one_pow]
  have hdrC : C d * C r = (1 : Polynomial K) := by rw [← map_mul, hdr, map_one]
  have hds : M.det * M.det = d := (pow_two _).symm
  refine ⟨?_, fun hab => ?_⟩
  · unfold single
    rw [lowRankPoly M S hp (fun _ : Fin 1 => a) (fun _ : Fin 1 => a) _ (selector_product_one a),
      Matrix.det_fin_one]
    change C d * (1 - (C r * X) * C (z a a)) = linRhs M S a
    calc
      _ = C d - (C d * C r) * C (z a a) * X := by ring
      _ = _ := by simp [hdrC, linRhs, hds, z]
  · let c := r * quadRight M S a b
    have hform : double M S a b =
        C d - C (z a b + z b a) * X + C c * X ^ 2 := by
      unfold double
      rw [lowRankPoly M S hp ![a,b] ![b,a] _ (selector_product_two a b hab), Matrix.det_fin_two]
      change C d * ((1 - (C r * X) * C (z a b)) * (1 - (C r * X) * C (z b a)) -
        (0 - (C r * X) * C (z a a)) * (0 - (C r * X) * C (z b b))) = _
      calc
        _ = C d - (C d * C r) * (C (z a b) + C (z b a)) * X +
            ((C d * C r) * C r) * (C (z a b) * C (z b a) - C (z a a) * C (z b b)) * X ^ 2 := by ring
        _ = _ := by simp [hdrC, c, quadRight, z]
    have hc : (double M S a b).coeff 2 = c := by
      rw [hform]
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    refine ⟨?_, ?_⟩
    · simpa only [quadRhs, hds, hc, z] using hform
    · rw [quadLeft, hds, hc]
      change d * (r * quadRight M S a b) = _
      rw [← mul_assoc, hdr, one_mul]

noncomputable def reversePoly {R : Type*} [CommRing R] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) R) : Polynomial R :=
  det (1 - (X : Polynomial R) • constMat A)

lemma reversePoly_map {R T : Type*} [CommRing R] [CommRing T] {m : ℕ}
    (f : R →+* T) (A : Matrix (Fin m) (Fin m) R) :
    reversePoly (A.map f) = (reversePoly A).map f := by
  unfold reversePoly
  change det _ = Polynomial.mapRingHom f (det _)
  rw [RingHom.map_det, RingHom.mapMatrix_apply]
  congr 1
  ext i j
  by_cases h : i = j <;>
    simp [Matrix.smul_apply, h, constMat]

lemma entries_symm {R : Type*} [CommRing R] {m : ℕ}
    (M S : Matrix (Fin m) (Fin m) R) (hS : Sᵀ = S) (a b : Fin m) :
    entries M S b a = entries M S a b := by
  have h : (entries M S)ᵀ = entries M S := by
    simp [entries, Matrix.transpose_mul, hS, Matrix.mul_assoc]
  exact congrArg (fun A => A a b) h

private theorem squareNatDegree {R : Type} [CommRing R]
    (hdom : ∀ x y : R, x * y = 0 → x = 0 ∨ y = 0) (q : Polynomial R) :
    (q * q).natDegree = q.natDegree + q.natDegree := by
  by_cases hq : q = 0
  · simp [hq]
  · apply natDegree_mul'
    intro h
    exact (hdom _ _ h).elim (leadingCoeff_ne_zero.mpr hq) (leadingCoeff_ne_zero.mpr hq)

private theorem linearNatDegreeLe {R : Type} [CommRing R] (a b : R) :
    (C a - C b * (X : Polynomial R)).natDegree ≤ 1 := by
  refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
  simpa only [pow_one] using (natDegree_C_mul_X_pow_le b 1)

private theorem linear_not_square {R : Type} [CommRing R] (a b : R)
    (hdom : ∀ x y : R, x * y = 0 → x = 0 ∨ y = 0) (hb : b ≠ 0) :
    ¬ ∃ q : Polynomial R, C a - C b * X = q * q := by
  rintro ⟨q, h⟩
  have hd := linearNatDegreeLe a b
  rw [h, squareNatDegree hdom] at hd
  have hzero : (q * q).coeff 1 = 0 :=
    coeff_eq_zero_of_natDegree_lt (by rw [squareNatDegree hdom]; omega)
  rw [← h] at hzero
  have : -b = 0 := by simpa [coeff_C, coeff_C_mul_X] using hzero
  exact hb (neg_eq_zero.mp this)

private theorem quadratic_not_square {R : Type} [CommRing R] (a b c : R)
    (hdom : ∀ x y : R, x * y = 0 → x = 0 ∨ y = 0)
    (hdisc : b * b - 4 * a * c ≠ 0) :
    ¬ ∃ q : Polynomial R, C a - C b * X + C c * X ^ 2 = q * q := by
  rintro ⟨q, h⟩
  have hd : (C a - C b * X + C c * X ^ 2).natDegree ≤ 2 :=
    natDegree_add_le_of_degree_le ((linearNatDegreeLe a b).trans (by decide))
      (natDegree_C_mul_X_pow_le c 2)
  rw [h, squareNatDegree hdom] at hd
  have hq2 : q.coeff 2 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hsq2 : (q * q).coeff 2 = q.coeff 1 * q.coeff 1 := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
      (fun ij => q.coeff ij.1 * q.coeff ij.2)]
    norm_num [Finset.sum_range_succ, hq2]
  have h0 := congrArg (fun p : Polynomial R => p.coeff 0) h
  have h1 := congrArg (fun p : Polynomial R => p.coeff 1) h
  have h2 := congrArg (fun p : Polynomial R => p.coeff 2) h
  simp only [coeff_add, coeff_sub, coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow] at h0 h1 h2
  norm_num [mul_coeff_one, hsq2] at h0 h1 h2
  have hb : b = -(2 * q.coeff 0 * q.coeff 1) := by linear_combination -h1
  apply hdisc
  rw [h0, hb, h2]
  ring

end PEqualNP.Outside.L_lib_7372_aux

open PEqualNP.Outside.L_lib_7372_aux

theorem PEqualNP.Outside.L_lib_7372 :
(∀ (R S : Type) [CommRing R] [CommRing S] (f : RingHom R S) (n : ℕ)
    (A : Matrix (Fin n) (Fin n) R),
  let Af : Matrix (Fin n) (Fin n) S := Matrix.map A (fun x => f x)
  let revR : Polynomial R :=
    Matrix.det
      ((1 : Matrix (Fin n) (Fin n) (Polynomial R)) -
        ((Polynomial.X : Polynomial R) • Matrix.map A (fun x => Polynomial.C x)))
  let revS : Polynomial S :=
    Matrix.det
      ((1 : Matrix (Fin n) (Fin n) (Polynomial S)) -
        ((Polynomial.X : Polynomial S) • Matrix.map Af (fun x => Polynomial.C x)))
  Matrix.charpoly Af = Polynomial.map f (Matrix.charpoly A) ∧
  revS = Polynomial.map f revR ∧
  ((∃ p : Polynomial R, Matrix.charpoly A = p * p) →
    ∃ q : Polynomial S, Matrix.charpoly Af = q * q) ∧
  ((∃ p : Polynomial R, revR = p * p) →
    ∃ q : Polynomial S, revS = q * q)) ∧
(∀ (R : Type) [CommRing R] (m : ℕ) (M S : Matrix (Fin m) (Fin m) R) (a : Fin m),
  let p0 : R := Matrix.det M
  let Z : Matrix (Fin m) (Fin m) R :=
    Matrix.adjugate M * S * Matrix.transpose (Matrix.adjugate M)
  let E1 : Matrix (Fin m) (Fin m) (Polynomial R) :=
    Matrix.of (fun (i j : Fin m) =>
      if i = a ∧ j = a then (Polynomial.X : Polynomial R) else (0 : Polynomial R))
  let D1 : Polynomial R :=
    Matrix.det
      (Matrix.fromBlocks
        (Matrix.map M (fun x => Polynomial.C x))
        (Matrix.map S (fun x => Polynomial.C x))
        E1
        (Matrix.map (Matrix.transpose M) (fun x => Polynomial.C x)))
  D1 = Polynomial.C (p0 * p0) - Polynomial.C (Z a a) * (Polynomial.X : Polynomial R) ∧
  ((∀ x y : R, x * y = (0 : R) → x = (0 : R) ∨ y = (0 : R)) →
    Z a a ≠ (0 : R) → ¬ ∃ q : Polynomial R, D1 = q * q)) ∧
(∀ (R : Type) [CommRing R] (m : ℕ) (M S : Matrix (Fin m) (Fin m) R),
  Matrix.transpose S = S →
  ∀ (a b : Fin m), a ≠ b →
    let p0 : R := Matrix.det M
    let Z : Matrix (Fin m) (Fin m) R :=
      Matrix.adjugate M * S * Matrix.transpose (Matrix.adjugate M)
    let E2 : Matrix (Fin m) (Fin m) (Polynomial R) :=
      Matrix.of (fun (i j : Fin m) =>
        if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then (Polynomial.X : Polynomial R)
        else (0 : Polynomial R))
    let D2 : Polynomial R :=
      Matrix.det
        (Matrix.fromBlocks
          (Matrix.map M (fun x => Polynomial.C x))
          (Matrix.map S (fun x => Polynomial.C x))
          E2
          (Matrix.map (Matrix.transpose M) (fun x => Polynomial.C x)))
    D2 =
      Polynomial.C (p0 * p0) -
        Polynomial.C ((2 : R) * Z a b) * (Polynomial.X : Polynomial R) +
        Polynomial.C (D2.coeff (2 : ℕ)) * (Polynomial.X : Polynomial R) ^ (2 : ℕ) ∧
    (p0 * p0) * D2.coeff (2 : ℕ) = Z a b * Z a b - Z a a * Z b b ∧
    ((2 : R) * Z a b) * ((2 : R) * Z a b) -
      (4 : R) * (p0 * p0) * D2.coeff (2 : ℕ) =
      (4 : R) * Z a a * Z b b ∧
    ((∀ x y : R, x * y = (0 : R) → x = (0 : R) ∨ y = (0 : R)) →
      (2 : R) ≠ (0 : R) → Z a a ≠ (0 : R) → Z b b ≠ (0 : R) →
      ¬ ∃ q : Polynomial R, D2 = q * q)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro R S _ _ f n A
    dsimp only
    have hA := Matrix.charpoly_map A f
    have hrev := reversePoly_map f A
    refine ⟨hA, hrev, ?_, ?_⟩
    · rintro ⟨p, hp⟩
      exact ⟨p.map f, by rw [hA, hp, Polynomial.map_mul]⟩
    · change (∃ p, reversePoly A = p * p) → ∃ q, reversePoly (A.map f) = q * q
      rintro ⟨p, hp⟩
      exact ⟨p.map f, by rw [hrev, hp, Polynomial.map_mul]⟩
  · intro R _ m M S a
    dsimp only
    have hform := (all_formulae M S a a (fun K _ N T hN => fieldFormulae K N T a a hN)).1
    refine ⟨hform, ?_⟩
    intro hdom ha
    change ¬ ∃ q, single M S a = q * q
    rw [hform]
    exact linear_not_square (M.det * M.det) (entries M S a a) hdom ha
  · intro R _ m M S hS a b hab
    dsimp only
    let z := entries M S
    let d := M.det * M.det
    let c := (double M S a b).coeff 2
    have hz : z b a = z a b := entries_symm M S hS a b
    have hsum : entries M S a b + entries M S b a = (2 : R) * z a b := by
      change z a b + z b a = (2 : R) * z a b
      rw [hz, two_mul]
    obtain ⟨hform, hcoeff⟩ :=
      (all_formulae M S a b (fun K _ N T hN => fieldFormulae K N T a b hN)).2 hab
    have hform' : double M S a b = Polynomial.C d - Polynomial.C ((2 : R) * z a b) *
        Polynomial.X + Polynomial.C c * Polynomial.X ^ 2 := by
      simpa only [quadRhs, hsum] using hform
    have hcoeff' : d * c = z a b * z a b - z a a * z b b := by
      change d * c = z a b * z b a - z a a * z b b at hcoeff
      rwa [hz] at hcoeff
    have hdisc : ((2 : R) * z a b) * ((2 : R) * z a b) - (4 : R) * d * c =
        (4 : R) * z a a * z b b := by
      linear_combination -4 * hcoeff'
    refine ⟨hform', hcoeff', hdisc, ?_⟩
    intro hdom h2 ha hb
    have hfour : (4 : R) ≠ 0 := by
      intro h4
      have h22 : (2 : R) * (2 : R) = 0 := by calc
        _ = 4 := by norm_num
        _ = _ := h4
      exact (hdom 2 2 h22).elim h2 h2
    have hprod : (4 : R) * z a a * z b b ≠ 0 := by
      intro hp
      exact (hdom _ _ hp).elim (fun h => (hdom _ _ h).elim hfour ha) hb
    change ¬ ∃ q, double M S a b = q * q
    rw [hform']
    exact quadratic_not_square d ((2 : R) * z a b) c hdom (fun h => hprod (hdisc.symm.trans h))

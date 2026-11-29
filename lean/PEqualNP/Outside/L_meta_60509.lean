import Mathlib
import PEqualNP.Defs
import PEqualNP.Outside.L_meta_29768

namespace PEqualNP.Outside.L_meta_60509_aux

def circuitFits (n m q : ℕ) (G : Fin q → Fin n → Fin m → Bool) (t : ℕ) : Prop :=
  let nonlinear := fun (g : PEqualNP.CircuitLowerBounds.Gate) =>
    (g.inputs.length == 2) &&
    xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
      (xor (g.op.eval [true, false]) (g.op.eval [true, true]))
  let depths := fun (width : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    C.gates.foldl (fun (ds : List ℕ) g =>
      ds ++ [(g.inputs.map (fun a => ds.getD a 0)).foldr max 0 + (nonlinear g).toNat])
      (List.replicate width 0)
  ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin q → ℕ),
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+m) C ∧
    (∀ g ∈ C.gates, g.inputs.length ≤ 2) ∧ C.gates.countP nonlinear ≤ t ∧
    ∀ j : Fin q, (depths (n+m) C).getD (tap j) 0 ≤ 1 ∧
      PEqualNP.Represents.Represents (G j) ⟨C.gates, tap j⟩

def circuitServes {K : Type} [Field K] [Algebra (ZMod 2) K] {k : ℕ}
  (basis : Module.Basis (Fin k) (ZMod 2) K) (bit : K →ₗ[ZMod 2] ZMod 2) (Y : Finset K) : Prop :=
  let n := k+1
  let point : Fin n → K := Fin.cases 0 basis
  let mult := fun (z : K) (x y : Fin n) => decide (bit (z * point x * point y) ≠ 0)
  let residual := fun {g : ℕ} (T : Fin g → Fin n → Fin n → Bool) (S : Finset (Fin g))
      (z : K) (x y : Fin n) => xor (mult z x y) (((S.filter (fun i => T i x y)).card % 2) == 1)
  ∃ (p : ℕ) (T : Fin p → Fin n → Fin n → Bool),
    circuitFits n n p T 1 ∧ ∀ z ∈ Y, ∃ S : Finset (Fin p),
      circuitFits n n 1 (fun _ => residual T S z) (k/2)

theorem det_one_add {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι (ZMod 2)) :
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

theorem nonempty_minors_iff (H : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) (ZMod 2)) :
    (∃ U : Finset (Fin 1), U.Nonempty ∧
      (∑ J ∈ ((Finset.univ : Finset (Fin 1 × Fin 2)).powerset.filter
        (fun J => J.image Prod.fst = U)),
        (H.submatrix (fun i : ↥J => i.val) (fun j : ↥J => j.val)).det) ≠ 0) ↔
      (1 + H).det = 0 := by
  classical
  have hU (U : Finset (Fin 1)) (h : U.Nonempty) : U = Finset.univ := by
    obtain ⟨i, hi⟩ := h
    apply Finset.eq_univ_of_forall
    intro j
    simpa only [Subsingleton.elim j i] using hi
  have himage (J : Finset (Fin 1 × Fin 2)) : J.image Prod.fst = Finset.univ ↔ J ≠ ∅ := by
    rw [← Finset.nonempty_iff_ne_empty]
    constructor
    · intro h
      exact Finset.image_nonempty.mp (h.symm ▸ (Finset.univ_nonempty : (Finset.univ : Finset (Fin 1)).Nonempty))
    · intro h
      exact hU _ (Finset.image_nonempty.mpr h)
  have hfilter : ((Finset.univ : Finset (Fin 1 × Fin 2)).powerset.filter
        (fun J => J.image Prod.fst = Finset.univ)) =
        (Finset.univ : Finset (Finset (Fin 1 × Fin 2))).erase ∅ := by
    ext J
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      himage, Finset.mem_erase, Finset.mem_univ, and_true]
  have hu : (Finset.univ : Finset (Fin 1)).Nonempty := Finset.univ_nonempty
  let D : (Finset (Fin 1 × Fin 2)) → ZMod 2 :=
    fun J => (H.submatrix (fun i : ↥J => i.val) (fun j : ↥J => j.val)).det
  have hs := Finset.sum_erase_add (s := (Finset.univ : Finset (Finset (Fin 1 × Fin 2))))
    D (Finset.mem_univ ∅)
  have hD : D ∅ = 1 := Matrix.det_isEmpty
  have h₂ : ∀ x : ZMod 2, x ≠ 0 ↔ x + 1 = 0 := by decide
  rw [det_one_add, ← hs, hD, ← h₂]
  constructor
  · rintro ⟨U, hu', h⟩
    rw [hU U hu', hfilter] at h
    exact h
  · intro h
    refine ⟨Finset.univ, hu, ?_⟩
    rwa [hfilter]

set_option maxHeartbeats 600000 in
theorem circuitServes_iff {K : Type} [Field K] [Algebra (ZMod 2) K]
    [FiniteDimensional (ZMod 2) K] {k : ℕ}
    (basis : Module.Basis (Fin k) (ZMod 2) K) (bit : K →ₗ[ZMod 2] ZMod 2)
    (hbit : bit ≠ 0) (hOdd : k % 2 = 1) (Y : Finset K) (hY : (0 : K) ∉ Y) :
    circuitServes basis bit Y ↔
    ∃ (u : Fin 2 → K) (f : Fin 2 → (K →ₗ[ZMod 2] ZMod 2)), ∀ z ∈ Y,
      (1 + (Matrix.of fun i j => f i (z⁻¹ * u j) : Matrix (Fin 2) (Fin 2) (ZMod 2))).det = 0 := by
  rw [show circuitServes basis bit Y ↔ _ from
    PEqualNP.Outside.L_meta_29768 K k basis bit hbit hOdd 1 Y hY]
  let e : (Fin 1 × Fin 2) ≃ Fin 2 := Equiv.uniqueProd (Fin 2) (Fin 1)
  have hdet (M : Matrix (Fin 2) (Fin 2) (ZMod 2)) :
      (1 + (M.submatrix e e)).det = (1 + M).det := by
    have hOne := Matrix.submatrix_one_equiv (α := ZMod 2) e
    have hAdd : (1 + M).submatrix e e =
        (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)).submatrix e e + M.submatrix e e := rfl
    calc
      _ = ((1 + M).submatrix e e).det := by rw [hAdd, hOne]
      _ = _ := Matrix.det_submatrix_equiv_self e _
  constructor
  · rintro ⟨u, f, h⟩
    refine ⟨fun j => u (e.symm j), fun i => f (e.symm i), fun z hz => ?_⟩
    rw [← hdet]
    have hM : (Matrix.of (fun i j => f (e.symm i) (z⁻¹ * u (e.symm j)))).submatrix e e =
        Matrix.of (fun i j => f i (z⁻¹ * u j)) := by
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.of_apply, Equiv.symm_apply_apply]
    rw [hM]
    exact (nonempty_minors_iff _).mp (h z hz)
  · rintro ⟨u, f, h⟩
    refine ⟨fun j => u (e j), fun i => f (e i), fun z hz => ?_⟩
    apply (nonempty_minors_iff _).mpr
    let A : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun i j => f i (z⁻¹ * u j)
    change (1 + A.submatrix e e).det = 0
    rw [hdet]
    exact h z hz

abbrev F := ZMod 2
abbrev V := Matrix (Fin 2) (Fin 2) F

def v (a b c d : F) : V := !![a, b; c, d]

def quad (x : V) : F := x 0 0 + x 1 1 + x 0 0 * x 1 1 + x 0 1 * x 1 0

def bl (x y : V) : F := x 0 0 * y 1 1 + x 1 1 * y 0 0 + x 0 1 * y 1 0 + x 1 0 * y 0 1

def cMat : V := v 1 0 0 0

def aMat : V := v 0 1 0 0

def bMat : V := v 0 0 1 0

def dMat : V := v 0 0 0 1

lemma bitOrZero (x : F) : x = 0 ∨ x = 1 := by revert x; decide

lemma mul_self (x : F) : x * x = x := by revert x; decide

lemma add_self (x : F) : x + x = 0 := by revert x; decide

lemma q_add (x y : V) : quad (x+y) = quad x + quad y + bl x y := by
  simp only [quad, bl, Matrix.add_apply]
  ring

lemma v_decomposition (a b c d : F) :
    v a b c d = a • cMat + b • aMat + c • bMat + d • dMat := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [v, cMat, aMat, bMat, dMat]

lemma q_linear (L : V →ₗ[F] V) (a b c d : F) :
    quad (L (v a b c d)) =
      quad (L cMat) * a + quad (L aMat) * b + quad (L bMat) * c + quad (L dMat) * d +
      bl (L cMat) (L aMat) * (a*b) + bl (L cMat) (L bMat) * (a*c) +
      bl (L cMat) (L dMat) * (a*d) + bl (L aMat) (L bMat) * (b*c) +
      bl (L aMat) (L dMat) * (b*d) + bl (L bMat) (L dMat) * (c*d) := by
  rw [v_decomposition]
  simp only [map_add, map_smul, Matrix.add_apply, Matrix.smul_apply, quad, bl, smul_eq_mul]
  linear_combination
    ((L cMat) 0 0 * (L cMat) 1 1 + (L cMat) 0 1 * (L cMat) 1 0) * mul_self a +
    ((L aMat) 0 0 * (L aMat) 1 1 + (L aMat) 0 1 * (L aMat) 1 0) * mul_self b +
    ((L bMat) 0 0 * (L bMat) 1 1 + (L bMat) 0 1 * (L bMat) 1 0) * mul_self c +
    ((L dMat) 0 0 * (L dMat) 1 1 + (L dMat) 0 1 * (L dMat) 1 0) * mul_self d

def anchor : Finset V := {v 1 0 0 0, v 1 1 0 0, v 1 0 1 0, v 0 1 1 0, v 0 0 0 1, v 1 0 0 1, v 0 1 0 1, v 1 1 0 1, v 0 0 1 1, v 1 0 1 1}

lemma quad_map_eq (L : V →ₗ[F] V) (hL : ∀ x ∈ anchor, quad (L x) = 1) :
    ∀ x, quad (L x) = quad x := by
  have h1 := hL (v 1 0 0 0) (by decide)
  have h3 := hL (v 1 1 0 0) (by decide)
  have h5 := hL (v 1 0 1 0) (by decide)
  have h6 := hL (v 0 1 1 0) (by decide)
  have h8 := hL (v 0 0 0 1) (by decide)
  have h9 := hL (v 1 0 0 1) (by decide)
  have h10 := hL (v 0 1 0 1) (by decide)
  have h11 := hL (v 1 1 0 1) (by decide)
  have h12 := hL (v 0 0 1 1) (by decide)
  have h13 := hL (v 1 0 1 1) (by decide)
  simp only [q_linear, mul_zero, mul_one, add_zero, zero_add] at h1 h3 h5 h6 h8 h9 h10 h11 h12 h13
  have e0 : quad (L cMat) = 1 := by
    exact h1
  have e1 : quad (L aMat) = 0 := by
    linear_combination -h11 + h3 + h9 + h10 - h1 - h8
  have e2 : quad (L bMat) = 0 := by
    linear_combination -h13 + h5 + h9 + h12 - h1 - h8
  have e3 : quad (L dMat) = 1 := by
    exact h8
  have e4 : bl (L cMat) (L aMat) = 0 := by
    linear_combination h11 - h10 - h9 + h8
  have e5 : bl (L cMat) (L bMat) = 0 := by
    linear_combination h13 - h12 - h9 + h8
  have e6 : bl (L cMat) (L dMat) = 1 := by
    linear_combination h9 - h8 - h1 - add_self (1 : F)
  have e7 : bl (L aMat) (L bMat) = 1 := by
    linear_combination h6 - e1 - e2
  have e8 : bl (L aMat) (L dMat) = 0 := by
    linear_combination h10 - e1 - e3
  have e9 : bl (L bMat) (L dMat) = 0 := by
    linear_combination h12 - e2 - e3
  intro x
  have hx : x = v (x 0 0) (x 0 1) (x 1 0) (x 1 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [hx, q_linear, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]
  simp [quad, v]

lemma card_anchor : anchor.card = 10 := by decide
lemma zero_not_mem_anchor : 0 ∉ anchor := by decide
lemma cMat_ne_zero : cMat ≠ 0 := by decide
lemma quad_map_surjective (L : V →ₗ[F] V) (hL : ∀ x ∈ anchor, quad (L x) = 1) :
    Function.Surjective L := by
  apply Finite.injective_iff_surjective.mp
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hx0 : L x = 0 := LinearMap.mem_ker.mp hx
  have h := quad_map_eq L hL
  have qx : quad x = 0 := by simpa [hx0, quad] using (h x).symm
  have hb (y : V) : bl x y = 0 := by
    have hy := h (x+y)
    rw [map_add, hx0, zero_add, h y, q_add, qx, zero_add] at hy
    exact add_eq_left.mp hy.symm
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [bl, dMat, v] using hb dMat
  · simpa [bl, bMat, v] using hb bMat
  · simpa [bl, aMat, v] using hb aMat
  · simpa [bl, cMat, v] using hb cMat

lemma pin_iff (L : V →ₗ[F] V) (hL : ∀ x ∈ anchor, quad (L x) = 1)
    (T : Finset V) (A : V)
    (hT : ∀ x, (∀ s ∈ T, quad (x + s) = 1) ↔ x = 0 ∨ x = A)
    (X : V) :
    (∀ s ∈ T, quad (X + L s) = 1) ↔ ∃ a : F, X = a • L A := by
  constructor
  · intro hX
    obtain ⟨x, rfl⟩ := quad_map_surjective L hL X
    have hxs : ∀ s ∈ T, quad (x+s) = 1 := by
      intro s hs
      rw [← quad_map_eq L hL, map_add]
      exact hX s hs
    rcases (hT x).mp hxs with rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
  · rintro ⟨a, rfl⟩ s hs
    rw [← map_smul, ← map_add, quad_map_eq L hL]
    have hpre : a • A = 0 ∨ a • A = A := by
      rcases bitOrZero a with rfl | rfl <;> simp
    exact (hT _).mpr hpre s hs

theorem determinant_iff (A : V) : (1 + A).det = 0 ↔ quad A = 1 := by
  have neg_eq (x : F) : -x = x := by revert x; decide
  have h : (1 + A).det = 1 + quad A := by
    rw [Matrix.det_fin_two]
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    simp [Matrix.add_apply, h01, Ne.symm h01, sub_eq_add_neg, neg_eq, quad]
    ring
  rw [h]
  have h₂ : ∀ x : F, 1 + x = 0 ↔ x = 1 := by decide
  exact h₂ _

def fieldMatrix {K : Type} [Field K] [Algebra F K]
    (u : Fin 2 → K) (f : Fin 2 → (K →ₗ[F] F)) : K →ₗ[F] V where
  toFun w := Matrix.of fun i j => f i (w * u j)
  map_add' := by
    intro w w'
    ext i j
    simp [add_mul]
  map_smul' := by
    intro c w
    ext i j
    simp

theorem translate_points {K : Type} [Field K] [DecidableEq K] [Algebra F K]
    [FiniteDimensional F K] {W : Type} [AddCommGroup W] [Module F W] [DecidableEq W]
    {k : ℕ} (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F)
    (hbit : bit ≠ 0) (hOdd : k % 2 = 1) (E : W →ₗ[F] K)
    (hE : ∀ L : W →ₗ[F] V, ∃ (u : Fin 2 → K) (f : Fin 2 → (K →ₗ[F] F)),
      ∀ w i j, f i (E w * u j) = L w i j)
    (S : Finset W) (hS : (0 : K) ∉ S.image (fun w => (E w)⁻¹)) :
    circuitServes basis bit (S.image (fun w => (E w)⁻¹)) ↔
      ∃ L : W →ₗ[F] V, ∀ w ∈ S, quad (L w) = 1 := by
  rw [circuitServes_iff basis bit hbit hOdd _ hS]
  constructor
  · rintro ⟨u, f, h⟩
    refine ⟨(fieldMatrix u f).comp E, fun w hw => (determinant_iff _).mp ?_⟩
    have hw' := h (E w)⁻¹ (Finset.mem_image_of_mem _ hw)
    change (1 + (Matrix.of fun i j => f i (E w * u j) : V)).det = 0
    simpa only [inv_inv] using hw'
  · rintro ⟨L, hL⟩
    obtain ⟨u, f, hf⟩ := hE L
    refine ⟨u, f, fun z hz => ?_⟩
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    have he : (Matrix.of fun i j => f i (((E w)⁻¹)⁻¹ * u j) : V) = L w := by
      ext i j
      simp only [Matrix.of_apply, inv_inv, hf]
    rw [he]
    exact (determinant_iff _).mpr (hL w hw)
end PEqualNP.Outside.L_meta_60509_aux

namespace PEqualNP.Outside.L_meta_60509_aux
open Module
theorem interpolate {K W : Type} [Field K] [Algebra F K] [FiniteDimensional F K]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W] (ι : W →ₗ[F] K) (hι : Function.Injective ι)
    (hdim : 2*finrank F W<finrank F K) (Ψ : W →ₗ[F] V) :
    ∃ (u : Fin 2 → K) (f : Fin 2 → (K →ₗ[F] F)),∀ w i j,f i (ι w*u j)=Ψ w i j := by
  classical
  have : Finite K := Module.finite_of_finite F
  have : Finite W := Module.finite_of_finite F
  have hcard : Nat.card (W × W) < Nat.card K := by
    rw [Nat.card_prod, Module.natCard_eq_pow_finrank (K := F) (V := W),
      Module.natCard_eq_pow_finrank (K := F) (V := K), ← pow_add, Nat.card_zmod]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  obtain ⟨t, ht⟩ : ∃ t : K, ∀ x y : W, ι x * (ι y)⁻¹ ≠ t := by
    by_contra hcon
    push_neg at hcon
    have hsurj : Function.Surjective (fun p : W × W => ι p.1 * (ι p.2)⁻¹) := fun t => by
      obtain ⟨x, y, h⟩ := hcon t
      exact ⟨(x, y), h⟩
    exact absurd (Nat.card_le_card_of_surjective _ hsurj) (not_le.mpr hcard)
  let T : W × W →ₗ[F] K := ι.coprod ((LinearMap.mulRight F t) ∘ₗ ι)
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
  let entry (i j : Fin 2) : V →ₗ[F] F :=
    {toFun := fun M => M i j,map_add' := by intros;rfl,map_smul' := by intros;rfl}
  let f (i : Fin 2) := (((entry i 0).comp Ψ).coprod ((entry i 1).comp Ψ)).comp g
  refine ⟨![1,t],f,?_⟩
  intro w i j
  fin_cases j
  · have eq : ι w*1=T (w,0) := by simp [hT]
    change f i (ι w*1)=_
    simp [f,eq,LinearMap.coprod_apply,hg',entry] <;> rfl
  · have eq : ι w*t=T (0,w) := by simp [hT]
    change f i (ι w*t)=_
    simp [f,eq,LinearMap.coprod_apply,hg',entry] <;> rfl

abbrev Word (r : Nat) := Fin r → F
abbrev Space (r : Nat) := V × Word r

theorem spaceDim (r : Nat) : finrank F (Space r)=4+r := by
  change finrank F (V × Word r)=_
  rw [Module.finrank_prod];simp [V,Word,Module.finrank_matrix]

theorem extendEmbedding {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K]
    (ι : Word r →ₗ[F] K) (inj : Function.Injective ι) (room : 4+r ≤ finrank F K) :
    ∃ E : Space r →ₗ[F] K,Function.Injective E ∧ ∀ x,E (0,x)=ι x := by
  classical
  obtain ⟨Q,direct⟩:=Submodule.exists_isCompl ι.range
  have eq:=Submodule.finrank_add_eq_of_isCompl direct
  rw [LinearMap.finrank_range_of_inj inj] at eq
  have dim : finrank F (Word r)=r := by simp [Word]
  have m : finrank F V=4 := by simp [V,Module.finrank_matrix]
  obtain ⟨J,ji⟩:=finrank_le_iff_exists_linearMap.mp (show finrank F V≤finrank F Q by omega)
  let E:Space r →ₗ[F] K := (Q.subtype.comp J).coprod ι
  have ev (v : V) (x : Word r) : E (v,x)=(J v : K)+ι x := by rfl
  refine ⟨E,LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_),by intro x;simp [ev]⟩
  rintro ⟨v,x⟩ zero
  rw [ev] at zero
  have neg : (J v : K)=ι (-x) := by rw [map_neg];exact eq_neg_of_add_eq_zero_left zero
  have both : (J v : K) ∈ ι.range ⊓ Q := ⟨⟨-x,neg.symm⟩,(J v).property⟩
  rw [direct.inf_eq_bot] at both
  have j0 : J v=0 := Subtype.ext (show (J v : K)=0 from both)
  have v0:=ji (j0.trans (map_zero J).symm)
  have x0 : ι x=0 := by simpa [j0] using zero
  exact Prod.ext v0 (inj (x0.trans (map_zero ι).symm))
end PEqualNP.Outside.L_meta_60509_aux

namespace PEqualNP.Outside.L_meta_60509_aux
def shifts : Finset V := {v 0 0 1 1,v 0 1 0 1,v 1 0 0 1,v 0 0 0 1}
def signPin (b : Bool) := if b then aMat else cMat

theorem fourShifts : shifts.card=4 := by decide
theorem shiftNonzero : ∀ x∈shifts,x≠0 := by decide
theorem pinOutside : ∀ b,signPin b∉shifts ∧ signPin b≠0 := by decide
theorem pinUnique : Function.Injective signPin := by decide
theorem shiftedTest : ∀ x : V,(∀ a∈shifts,quad (x+a)=1) ↔ x=0 ∨ x=cMat := by decide +kernel
theorem signTest : ∀ b (a : F),quad (signPin b + a • cMat)=1 ↔ decide (a≠0)=b := by decide +kernel
theorem sampleTest : ∀ a : F,quad (a • cMat)=1 ↔ a≠0 := by decide
theorem shiftedPass (a : F) {s : V} (hs : s∈shifts) : quad (s+a • cMat)=1 := by
  rw [add_comm];apply (shiftedTest _).mpr _ s hs
  rcases bitOrZero a with rfl|rfl <;> simp
end PEqualNP.Outside.L_meta_60509_aux

namespace PEqualNP.Outside.L_meta_60509_aux
open scoped Classical

def unitW (i : Fin r) : Word r := Pi.single i 1
theorem unitNZ (i : Fin r) : unitW i≠0 := by
  intro h;have :=congrFun h i;simpa [unitW] using this
theorem unitInj : Function.Injective (unitW (r:=r)) := by
  intro i j h;by_contra ne;have :=congrFun h i;simp [unitW,Pi.single_apply,ne,Ne.symm ne] at this

def fixPt (v : V) : Space r := (v,0)
def shiftPt (p : Fin r × V) : Space r := (p.2,unitW p.1)
def pinPt (p : Fin r × Bool) : Space r := (signPin p.2,unitW p.1)
def dataPt (x : Word r) : Space r := (0,x)
def frame (r : Nat) : Finset (Space r) := anchor.image fixPt ∪ (Finset.univ ×ˢ shifts).image shiftPt

theorem frameMem (w : Space r) : w∈frame r ↔ (∃ v∈anchor,w=fixPt v) ∨ ∃ i v,v∈shifts ∧ w=shiftPt (i,v) := by
  simp only [frame,Finset.mem_union,Finset.mem_image,Finset.mem_product,Finset.mem_univ,true_and]
  constructor
  · rintro (⟨v,h,e⟩|⟨⟨i,v⟩,h,e⟩)
    · exact Or.inl ⟨v,h,e.symm⟩
    · exact Or.inr ⟨i,v,h,e.symm⟩
  · rintro (⟨v,h,e⟩|⟨i,v,h,e⟩)
    · exact Or.inl ⟨v,h,e.symm⟩
    · exact Or.inr ⟨(i,v),h,e.symm⟩

theorem frameCard (r) : (frame r).card=10+4*r := by
  have injF : Function.Injective (fixPt (r:=r)) := fun _ _ h => congrArg Prod.fst h
  have injS : Function.Injective (shiftPt (r:=r)) := fun _ _ h => Prod.ext (unitInj (congrArg Prod.snd h)) (congrArg Prod.fst h)
  unfold frame
  rw [Finset.card_union_of_disjoint,Finset.card_image_of_injective _ injF,Finset.card_image_of_injective _ injS,
    Finset.card_product,Finset.card_univ,Fintype.card_fin,card_anchor,fourShifts,Nat.mul_comm]
  apply Finset.disjoint_left.mpr
  intro w h k
  obtain ⟨v,_,rfl⟩:=Finset.mem_image.mp h
  obtain ⟨⟨i,a⟩,_,e⟩:=Finset.mem_image.mp k
  exact unitNZ i (congrArg Prod.snd e)

theorem frameFirst {w : Space r} (h : w∈frame r) : w.1≠0 := by
  rcases (frameMem w).mp h with ⟨v,hv,rfl⟩|⟨i,v,hv,rfl⟩
  · change v≠0;intro e;subst v;exact zero_not_mem_anchor hv
  · exact shiftNonzero v hv

theorem pinPtInj : Function.Injective (pinPt (r:=r)) := fun _ _ h =>
  Prod.ext (unitInj (congrArg Prod.snd h)) (pinUnique (congrArg Prod.fst h))
theorem pinPtOut (p : Fin r × Bool) : pinPt p∉frame r := by
  intro h;rcases (frameMem _).mp h with ⟨v,_,e⟩|⟨i,v,hv,e⟩
  · exact unitNZ p.1 (congrArg Prod.snd e)
  · have eq : signPin p.2=v := congrArg Prod.fst e
    exact (pinOutside p.2).1 (eq ▸ hv)

def dot (y x : Word r) : F := ∑ i,y i*x i
def dotLin (y : Word r) : Word r →ₗ[F] F := ∑ i,y i • LinearMap.proj i
theorem dotVal (y x : Word r) : dotLin y x=dot y x := by simp [dotLin,dot,LinearMap.sum_apply]
theorem dotUnit (y : Word r) (i) : dot y (unitW i)=y i := by simp [dot,unitW,Pi.single_apply]
end PEqualNP.Outside.L_meta_60509_aux

namespace PEqualNP.Outside.L_meta_60509_aux
open scoped Classical
def combined (P : Finset (Fin r × Bool)) (X : Finset (Word r)) :=
  frame r ∪ (P.image pinPt ∪ X.image dataPt)
def pass (y : Word r) (P : Finset (Fin r × Bool)) (X : Finset (Word r)) :=
  (∀ p∈P,decide (y p.1≠0)=p.2) ∧ ∀ x∈X,dot y x≠0

theorem form (Ψ : Space r →ₗ[F] V) (ok : ∀ w∈frame r,quad (Ψ w)=1) :
    ∃ y : Word r,∀ v x,quad (Ψ (v,x))=quad (v+dot y x • cMat) := by
  let L:=Ψ.comp (LinearMap.inl F V (Word r))
  let T:=Ψ.comp (LinearMap.inr F V (Word r))
  have add (v x) : Ψ (v,x)=L v+T x := by
    change Ψ (v,x)=Ψ (v,0)+Ψ (0,x)
    rw [←map_add];simp
  have good : ∀ a∈anchor,quad (L a)=1 := fun a ha => ok (fixPt a) ((frameMem _).mpr (Or.inl ⟨a,ha,rfl⟩))
  have un i : ∃ a : F,T (unitW i)=a • L cMat := by
    apply (pin_iff L good shifts cMat shiftedTest _).mp
    intro v hv
    have h:=ok (shiftPt (i,v)) ((frameMem _).mpr (Or.inr ⟨i,v,hv,rfl⟩))
    change quad (Ψ (v,unitW i))=1 at h;rw [add,add_comm] at h;exact h
  choose y hy using un
  have maps : T=(LinearMap.toSpanSingleton F V (L cMat)).comp (dotLin y) := by
    apply (Pi.basisFun F (Fin r)).ext
    intro i
    simp only [Pi.basisFun_apply,LinearMap.comp_apply,LinearMap.toSpanSingleton_apply]
    change T (unitW i)=dotLin y (unitW i) • L cMat
    rw [dotVal,dotUnit,hy]
  refine ⟨y,fun v x => ?_⟩
  have tx : T x=dot y x • L cMat := by rw [maps]; change dotLin y x • L cMat=_;rw [dotVal]
  rw [add,tx,←map_smul,←map_add,quad_map_eq L good]

theorem detector (P : Finset (Fin r × Bool)) (X : Finset (Word r)) :
    (∃ Ψ : Space r →ₗ[F] V,∀ w∈combined P X,quad (Ψ w)=1) ↔ ∃ y,pass y P X := by
  constructor
  · rintro ⟨Ψ,spec⟩
    obtain ⟨y,values⟩:=form Ψ (fun w hw => spec w (Finset.mem_union_left _ hw))
    refine ⟨y,?_,?_⟩
    · intro p hp
      have m:=spec (pinPt p) (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)))
      change quad (Ψ (signPin p.2,unitW p.1))=1 at m
      rw [values,dotUnit] at m
      exact (signTest _ _).mp m
    · intro x hx
      have m:=spec (dataPt x) (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)))
      change quad (Ψ (0,x))=1 at m;rw [values,zero_add] at m
      exact (sampleTest _).mp m
  · rintro ⟨y,hp,hx⟩
    let Ψ : Space r →ₗ[F] V := (LinearMap.id : V →ₗ[F] V).coprod ((LinearMap.toSpanSingleton F V cMat).comp (dotLin y))
    have ev (a x) : Ψ (a,x)=a+dot y x • cMat := by simp [Ψ,LinearMap.coprod_apply,dotVal]
    refine ⟨Ψ,fun w hw => ?_⟩
    rcases Finset.mem_union.mp hw with fr|rem
    · rcases (frameMem _).mp fr with ⟨a,ha,rfl⟩|⟨i,v,hv,rfl⟩
      · change quad (Ψ (a,0))=1;rw [ev];simpa [dot] using (show ∀ a∈anchor,quad a=1 by decide +kernel) a ha
      · change quad (Ψ (v,unitW i))=1;rw [ev,dotUnit];exact shiftedPass _ hv
    · rcases Finset.mem_union.mp rem with piM|daM
      · obtain ⟨p,h,rfl⟩:=Finset.mem_image.mp piM
        change quad (Ψ (signPin p.2,unitW p.1))=1;rw [ev,dotUnit];exact (signTest _ _).mpr (hp _ h)
      · obtain ⟨x,h,rfl⟩:=Finset.mem_image.mp daM
        change quad (Ψ (0,x))=1;rw [ev,zero_add];exact (sampleTest _).mpr (hx _ h)
end PEqualNP.Outside.L_meta_60509_aux

namespace PEqualNP.Outside.L_meta_60509_aux
open scoped Classical
def group {α : Type} [DecidableEq α] (owner : Fin m → Fin h) (c : Fin h) (P : Fin m → Finset α) :=
  Finset.univ.biUnion (fun j => if owner j=c then P j else ∅)

theorem groupMem {α : Type} [DecidableEq α] (owner : Fin m → Fin h) (c : Fin h) (P : Fin m → Finset α) (x : α) :
    x∈group owner c P ↔ ∃ j,owner j=c ∧ x∈P j := by
  simp only [group,Finset.mem_biUnion,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨j,hj⟩;split at hj
    · exact ⟨j,by assumption,hj⟩
    · simp at hj
  · rintro ⟨j,hc,hj⟩;exact ⟨j,by simpa [hc] using hj⟩

theorem groupSet {α β γ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (ow : Fin m → Fin h) (c : Fin h) (p : Fin m → Finset α) (x : Fin m → Finset β) (f : α → γ) (g : β → γ) :
    group ow c (fun j => (p j).image f ∪ (x j).image g)=
      (group ow c p).image f ∪ (group ow c x).image g := by
  ext a;simp only [groupMem,Finset.mem_image,Finset.mem_union];constructor
  · rintro ⟨j,hj,⟨v,mem,eq⟩|⟨v,mem,eq⟩⟩
    · exact Or.inl ⟨v,⟨j,hj,mem⟩,eq⟩
    · exact Or.inr ⟨v,⟨j,hj,mem⟩,eq⟩
  · rintro (⟨v,⟨j,hj,mem⟩,eq⟩|⟨v,⟨j,hj,mem⟩,eq⟩)
    · exact ⟨j,hj,Or.inl ⟨v,mem,eq⟩⟩
    · exact ⟨j,hj,Or.inr ⟨v,mem,eq⟩⟩

theorem menuCover {K : Type} [DecidableEq K]
    (C : Finset K) (pin : Fin r × Bool → K) (data : Word r → K) (serves : Finset K → Prop)
    (charac : ∀ (P : Finset (Fin r × Bool)) (X : Finset (Word r)), (0 : Word r)∉X →
      (serves (C ∪ (P.image pin ∪ X.image data)) ↔ ∃ y : Word r,
       (∀ p∈P,decide (y p.1≠0)=p.2) ∧ ∀ x∈X,dot y x≠0))
    (m h : Nat) (P : Fin m → Finset (Fin r × Bool)) (X : Fin m → Finset (Word r)) (b : Fin m → Nat)
    (nz : ∀ j,(0 : Word r)∉X j) :
    (∃ (ow : Fin m → Fin h) (D : Fin m → Finset (Word r)),
      (∀ j,D j⊆X j ∧ (D j).card≤b j) ∧ ∀ c,serves (C ∪ group ow c (fun j => (P j).image pin ∪ (X j\D j).image data))) ↔
    ∃ masks : Fin h → Word r,∀ j,∃ c,(∀ p∈P j,decide (masks c p.1≠0)=p.2) ∧
      ((X j).filter (fun x => dot (masks c) x=0)).card≤b j := by
  have grouped (ow : Fin m → Fin h) (c) (D : Fin m → Finset (Word r)) :
      serves (C ∪ group ow c (fun j => (P j).image pin ∪ (X j\D j).image data)) ↔
      ∃ y : Word r,∀ j,ow j=c → (∀ p∈P j,decide (y p.1≠0)=p.2) ∧ ∀ x∈X j\D j,dot y x≠0 := by
    rw [groupSet,charac]
    · constructor
      · rintro ⟨y,tests,points⟩
        exact ⟨y,fun j eq => ⟨fun p hp => tests p ((groupMem ..).mpr ⟨j,eq,hp⟩),fun x hx => points x ((groupMem ..).mpr ⟨j,eq,hx⟩)⟩⟩
      · rintro ⟨y,all⟩;refine ⟨y,?_,?_⟩
        · intro p hp;obtain ⟨j,eq,hj⟩:=(groupMem ..).mp hp;exact (all j eq).1 _ hj
        · intro x hx;obtain ⟨j,eq,hj⟩:=(groupMem ..).mp hx;exact (all j eq).2 _ hj
    · intro bad;obtain ⟨j,_,mem⟩:=(groupMem ..).mp bad;exact nz j (Finset.mem_sdiff.mp mem).1
  constructor
  · rintro ⟨ow,D,bounds,all⟩
    have ys c := (grouped ow c D).mp (all c)
    choose masks test using ys
    refine ⟨masks,fun j => ⟨ow j,(test _ j rfl).1,?_⟩⟩
    apply (Finset.card_le_card _).trans (bounds j).2
    intro x hx;obtain ⟨m,z⟩:=Finset.mem_filter.mp hx
    by_contra no;exact (test _ j rfl).2 x (Finset.mem_sdiff.mpr ⟨m,no⟩) z
  · rintro ⟨masks,hits⟩
    choose ow signs budget using hits
    let D j := (X j).filter (fun x => dot (masks (ow j)) x=0)
    refine ⟨ow,D,fun j => ⟨Finset.filter_subset ..,budget j⟩,fun c => (grouped ow c D).mpr ⟨masks c,?_⟩⟩
    rintro j rfl
    refine ⟨signs j,fun x hx zero => ?_⟩
    obtain ⟨present,no⟩:=Finset.mem_sdiff.mp hx
    exact no (Finset.mem_filter.mpr ⟨present,zero⟩)
end PEqualNP.Outside.L_meta_60509_aux

namespace PEqualNP.Outside.L_meta_60509_aux
open Module
open scoped Classical
theorem lifted {K : Type} [Field K] [DecidableEq K] [Algebra F K] [FiniteDimensional F K]
    (ι : Word r →ₗ[F] K) (inj : Function.Injective ι) (odd : finrank F K % 2=1) (room : 2*(r+4)≤finrank F K) :
    ∃ (C : Finset K) (pin : Fin r × Bool → K),
      C.card=10+4*r ∧ (∀ z∈C,z≠0 ∧ z⁻¹∉ι.range) ∧ Function.Injective pin ∧
      (∀ p,pin p≠0 ∧ pin p∉C ∧ (pin p)⁻¹∉ι.range) ∧
      ∀ (basis : Basis (Fin (finrank F K)) F K) (bit : K →ₗ[F] F),bit≠0 →
      ∀ (P : Finset (Fin r × Bool)) (X : Finset (Word r)),0∉X →
      (circuitServes basis bit (C ∪ (P.image pin ∪ X.image (fun x => (ι x)⁻¹))) ↔ ∃ y,pass y P X) := by
  classical
  obtain ⟨E,ei,embed⟩:=extendEmbedding ι inj (by omega)
  let code (w : Space r) := (E w)⁻¹
  have ci : Function.Injective code := fun _ _ h => ei (inv_injective h)
  have clear (w : Space r) (nz : w.1≠0) : code w≠0 ∧ (code w)⁻¹∉ι.range := by
    constructor
    · intro h
      have e : w=0 := ei ((inv_eq_zero.mp h).trans (map_zero E).symm)
      exact nz (congrArg Prod.fst e)
    · rintro ⟨x,h⟩
      change ι x=((E w)⁻¹)⁻¹ at h;rw [inv_inv,←embed] at h
      exact nz (congrArg Prod.fst (ei h).symm)
  refine ⟨(frame r).image code,fun p => code (pinPt p),?_,?_,ci.comp pinPtInj,?_,?_⟩
  · rw [Finset.card_image_of_injective _ ci,frameCard]
  · intro y hy;obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hy;exact clear _ (frameFirst hw)
  · intro p
    have c:=clear (pinPt p) (pinOutside p.2).2
    refine ⟨c.1,?_,c.2⟩
    intro m;obtain ⟨u,hu,e⟩:=Finset.mem_image.mp m;exact pinPtOut p (ci e ▸ hu)
  · intro basis bit nonzero P X nz
    have img : (combined P X).image code=(frame r).image code ∪
        (P.image (fun p => code (pinPt p)) ∪ X.image (fun x => (ι x)⁻¹)) := by
      simp only [combined,Finset.image_union,Finset.image_image,Function.comp_def]
      have same (x : Word r) : code (dataPt x)=(ι x)⁻¹ := congrArg Inv.inv (embed x)
      simp only [same]
    have no : (0 : K)∉(combined P X).image code := by
      intro mem;obtain ⟨w,hw,z⟩:=Finset.mem_image.mp mem
      have e : w=0 := ei ((inv_eq_zero.mp z).trans (map_zero E).symm)
      rcases Finset.mem_union.mp hw with fr|more
      · exact frameFirst fr (congrArg Prod.fst e)
      · rcases Finset.mem_union.mp more with pm|xm
        · obtain ⟨p,_,rfl⟩:=Finset.mem_image.mp pm;exact (pinOutside p.2).2 (congrArg Prod.fst e)
        · obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp xm
          have zero : x=0 := congrArg Prod.snd e;exact nz (zero ▸ hx)
    have dim : 2*finrank F (Space r)<finrank F K := by rw [spaceDim];omega
    rw [←img]
    exact (translate_points basis bit nonzero odd E (interpolate E ei dim) (combined P X) no).trans (detector P X)
end PEqualNP.Outside.L_meta_60509_aux

open PEqualNP.Outside.L_meta_60509_aux in
theorem PEqualNP.Outside.L_meta_60509 : (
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
          ∀ (m h : ℕ) (P : Fin m → Finset (Fin r × Bool)) (X : Fin m → Finset V)
            (b : Fin m → ℕ), (∀ j, (0 : V) ∉ X j) →
            let feasible := ∃ (owner : Fin m → Fin h) (D : Fin m → Finset V),
              (∀ j, D j ⊆ X j ∧ (D j).card ≤ b j) ∧
              ∀ c : Fin h, serves basis bit (C ∪ Finset.univ.biUnion (fun j =>
                if owner j = c then
                  (P j).image pin ∪ ((X j \ D j).image (fun x => (ι x)⁻¹))
                else ∅))
            feasible ↔ ∃ masks : Fin h → V, ∀ j : Fin m, ∃ c : Fin h,
              (∀ p ∈ P j, decide (masks c p.1 ≠ 0) = p.2) ∧
              ((X j).filter (fun x => (∑ i, masks c i * x i) = 0)).card ≤ b j
) := by
  intro nonlinear depths fits F K _ _ _ _ k serves odd r room W ι inj
  obtain ⟨C,pin,card,clear,unique,separate,det⟩:=lifted ι inj odd room
  refine ⟨C,pin,card,clear,unique,separate,?_⟩
  intro basis bit nonzero m h P X b nz
  exact menuCover C pin (fun x => (ι x)⁻¹) (circuitServes basis bit) (det basis bit nonzero) m h P X b nz

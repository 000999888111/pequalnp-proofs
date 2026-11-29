import Mathlib
import PEqualNP.Defs
import PEqualNP.Outside.L_meta_29768

namespace PEqualNP.Outside.L_meta_59387

private def circuitFits (n m q : ℕ) (G : Fin q → Fin n → Fin m → Bool) (t : ℕ) : Prop :=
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

private def circuitServes {K : Type} [Field K] [Algebra (ZMod 2) K] {k : ℕ}
  (basis : Module.Basis (Fin k) (ZMod 2) K) (bit : K →ₗ[ZMod 2] ZMod 2) (Y : Finset K) : Prop :=
  let n := k+1
  let point : Fin n → K := Fin.cases 0 basis
  let mult := fun (z : K) (x y : Fin n) => decide (bit (z * point x * point y) ≠ 0)
  let residual := fun {g : ℕ} (T : Fin g → Fin n → Fin n → Bool) (S : Finset (Fin g))
      (z : K) (x y : Fin n) => xor (mult z x y) (((S.filter (fun i => T i x y)).card % 2) == 1)
  ∃ (p : ℕ) (T : Fin p → Fin n → Fin n → Bool),
    circuitFits n n p T 1 ∧ ∀ z ∈ Y, ∃ S : Finset (Fin p),
      circuitFits n n 1 (fun _ => residual T S z) (k/2)

-- The principal minor expansion is taken from L-meta-29768, PR 42077.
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

private theorem nonempty_minors_iff (H : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) (ZMod 2)) :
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
private theorem circuitServes_iff {K : Type} [Field K] [Algebra (ZMod 2) K]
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

private abbrev M := Matrix (Fin 2) (Fin 2) (ZMod 2)

private theorem fieldEmbedding {K W : Type} [Field K] [Algebra (ZMod 2) K]
    [FiniteDimensional (ZMod 2) K] [AddCommGroup W] [Module (ZMod 2) W]
    [FiniteDimensional (ZMod 2) W]
    (h : 2 * Module.finrank (ZMod 2) W ≤ Module.finrank (ZMod 2) K) :
    ∃ E : W →ₗ[ZMod 2] K, Function.Injective E ∧
      ∀ L : W →ₗ[ZMod 2] M,
        ∃ (u : Fin 2 → K) (f : Fin 2 → (K →ₗ[ZMod 2] ZMod 2)),
          ∀ w i j, f i (E w * u j) = L w i j := by
  classical
  let : Finite K := Finite.of_injective _ (Module.finBasis (ZMod 2) K).repr.injective
  let A := Module.finBasis (ZMod 2) W
  let P := Field.powerBasisOfFiniteOfSeparable (ZMod 2) K
  have hP := P.finrank
  let ind (i : Fin (Module.finrank (ZMod 2) W)) (j : Fin 2) : Fin P.dim :=
    ⟨2 * i.val + j.val, by omega⟩
  have hind : Function.Injective (fun ij : Fin (Module.finrank (ZMod 2) W) × Fin 2 =>
      ind ij.1 ij.2) := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ he
    change ind i j = ind i' j' at he
    have hval := congrArg Fin.val he
    change 2 * i.val + j.val = 2 * i'.val + j'.val at hval
    have hj : j.val < 2 := j.isLt
    have hj' : j'.val < 2 := j'.isLt
    have hi : i = i' := Fin.ext (by omega)
    have hjj : j = j' := Fin.ext (by omega)
    exact Prod.ext hi hjj
  let E := A.constr (ZMod 2) (fun i => P.basis (ind i 0))
  refine ⟨E, A.injective_constr_of_linearIndependent
      (P.basis.linearIndependent.comp _ (fun i i' he =>
        congrArg Prod.fst (hind (a₁ := (i, 0)) (a₂ := (i', 0)) he))), ?_⟩
  intro L
  let u : Fin 2 → K := fun j => P.gen ^ j.val
  let values (r : Fin 2) : Fin P.dim → ZMod 2 :=
    Function.extend (fun ij : Fin (Module.finrank (ZMod 2) W) × Fin 2 => ind ij.1 ij.2) (fun ij => L (A ij.1) r ij.2) 0
  let f (r : Fin 2) := P.basis.constr (ZMod 2) (values r)
  refine ⟨u, f, fun w r j => ?_⟩
  let left : W →ₗ[ZMod 2] ZMod 2 := (f r).comp ((Algebra.lmul (ZMod 2) K (u j)).comp E)
  let entry : M →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun m => m r j
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have heq : left = entry.comp L := by
    apply A.ext
    intro i
    change f r (u j * E (A i)) = L (A i) r j
    have hpow : u j * E (A i) = P.basis (ind i j) := by
      rw [show E (A i) = P.basis (ind i 0) from A.constr_basis _ _ _,
        P.basis_eq_pow, P.basis_eq_pow, mul_comm, ← pow_add]
      rfl
    rw [hpow]
    exact (P.basis.constr_basis _ _ _).trans (hind.extend_apply _ _ (i, j))
  have hw := LinearMap.congr_fun heq w
  change f r (u j * E w) = L w r j at hw
  simpa only [mul_comm (u j)] using hw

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

def pinA : Finset V := {v 1 0 0 0, v 1 1 0 0, v 0 0 0 1, v 1 0 0 1, v 0 1 0 1, v 1 1 0 1}

def pinB : Finset V := {v 1 0 0 0, v 1 0 1 0, v 0 0 0 1, v 1 0 0 1, v 0 0 1 1, v 1 0 1 1}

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
lemma card_pinA : pinA.card = 6 := by decide
lemma card_pinB : pinB.card = 6 := by decide
lemma zero_not_mem_anchor : 0 ∉ anchor := by decide
lemma cMat_ne_zero : cMat ≠ 0 := by decide
lemma pinA_subset_anchor : pinA ⊆ anchor := by decide
lemma pinB_subset_anchor : pinB ⊆ anchor := by decide

lemma mem_anchor (x : V) : x ∈ anchor ↔ quad x = 1 := by
  revert x
  decide +kernel

lemma pinA_table (x : V) :
    (∀ s ∈ pinA, quad (x + s) = 1) ↔ x = 0 ∨ x = aMat := by
  revert x
  decide +kernel

lemma pinB_table (x : V) :
    (∀ s ∈ pinB, quad (x + s) = 1) ↔ x = 0 ∨ x = bMat := by
  revert x
  decide +kernel

lemma quad_and (a b : F) : quad (a • aMat + b • bMat) = a * b := by
  revert a b
  decide

lemma quad_nand (a b : F) : quad (cMat + (a • aMat + b • bMat)) = 1 + a * b := by
  revert a b
  decide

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

private lemma pin_iff (L : V →ₗ[F] V) (hL : ∀ x ∈ anchor, quad (L x) = 1)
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

lemma pinA_iff (L : V →ₗ[F] V) (hL : ∀ x ∈ anchor, quad (L x) = 1) (X : V) :
    (∀ s ∈ pinA, quad (X + L s) = 1) ↔ ∃ a : F, X = a • L aMat :=
  pin_iff L hL pinA aMat pinA_table X

lemma pinB_iff (L : V →ₗ[F] V) (hL : ∀ x ∈ anchor, quad (L x) = 1) (X : V) :
    (∀ s ∈ pinB, quad (X + L s) = 1) ↔ ∃ b : F, X = b • L bMat :=
  pin_iff L hL pinB bMat pinB_table X

abbrev Config (p d : ℕ) := V × ((Fin p → F) × (Fin d → F))

def oneHot {m : ℕ} (i : Fin m) : Fin m → F := Pi.single i 1

lemma oneHot_injective {m : ℕ} : Function.Injective (@oneHot m) := by
  intro i j h
  by_contra hn
  have hi := congrFun h i
  simp [oneHot, Pi.single_eq_of_ne hn] at hi

lemma oneHot_ne_zero {m : ℕ} (i : Fin m) : oneHot i ≠ 0 := by
  intro h
  have hi := congrFun h i
  simp [oneHot] at hi

lemma zero_ne_oneHot {m : ℕ} (i : Fin m) : 0 ≠ oneHot i :=
  Ne.symm (oneHot_ne_zero i)

lemma oneHot_eq_iff {m : ℕ} {i j : Fin m} : oneHot i = oneHot j ↔ i = j :=
  oneHot_injective.eq_iff

def requestPoint {p d : ℕ} (t : Fin d → F) (i : Fin p) : Config p d := (0, oneHot i, t)

lemma requestPoint_injective {p d : ℕ} (t : Fin d → F) :
    Function.Injective (@requestPoint p d t) := by
  intro i j h
  exact oneHot_injective (congrArg (fun x : Config p d => x.2.1) h)

lemma requestPoint_ne_zero {p d : ℕ} (t : Fin d → F) (i : Fin p) :
    requestPoint t i ≠ 0 := by
  intro h
  exact oneHot_ne_zero i (congrArg (fun x : Config p d => x.2.1) h)

private abbrev SetupIndex {p d : ℕ} (J : Fin p → Finset (Fin d → F)) :=
  ↥anchor ⊕ ((Fin p × ↥pinA) ⊕ ((Fin d × ↥pinB) ⊕ (Σ i : Fin p, ↥(J i))))

private def setupEval {p d : ℕ} (J : Fin p → Finset (Fin d → F)) : SetupIndex J → Config p d
  | .inl m => (m.val, 0, 0)
  | .inr (.inl (i, m)) => (m.val, oneHot i, 0)
  | .inr (.inr (.inl (j, m))) => (m.val, 0, oneHot j)
  | .inr (.inr (.inr ⟨i, w⟩)) => (cMat, oneHot i, w.val)

def setupPoints {p d : ℕ} (J : Fin p → Finset (Fin d → F)) : Finset (Config p d) :=
  Finset.univ.image (setupEval J)

lemma mem_setupPoints {p d : ℕ} (J : Fin p → Finset (Fin d → F)) (x : Config p d) :
    x ∈ setupPoints J ↔
      (∃ m ∈ anchor, x = (m, 0, 0)) ∨
      (∃ i m, m ∈ pinA ∧ x = (m, oneHot i, 0)) ∨
      (∃ j m, m ∈ pinB ∧ x = (m, 0, oneHot j)) ∨
      (∃ i w, w ∈ J i ∧ x = (cMat, oneHot i, w)) := by
  simp only [setupPoints, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨m | (⟨i, m⟩ | (⟨j, m⟩ | ⟨i, w⟩)), rfl⟩
    · exact Or.inl ⟨m.val, m.property, rfl⟩
    · exact Or.inr (Or.inl ⟨i, m.val, m.property, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨j, m.val, m.property, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, w.val, w.property, rfl⟩))
  · rintro (⟨m, hm, rfl⟩ | ⟨i, m, hm, rfl⟩ | ⟨j, m, hm, rfl⟩ | ⟨i, w, hw, rfl⟩)
    · exact ⟨.inl ⟨m, hm⟩, rfl⟩
    · exact ⟨.inr (.inl (i, ⟨m, hm⟩)), rfl⟩
    · exact ⟨.inr (.inr (.inl (j, ⟨m, hm⟩))), rfl⟩
    · exact ⟨.inr (.inr (.inr ⟨i, ⟨w, hw⟩⟩)), rfl⟩

private lemma setupEval_injective {p d : ℕ} (J : Fin p → Finset (Fin d → F))
    (hJ : ∀ i, 0 ∉ J i) : Function.Injective (setupEval J) := by
  rintro (m | (⟨i, m⟩ | (⟨j, m⟩ | ⟨i, w⟩))) (m' | (⟨i', m'⟩ | (⟨j', m'⟩ | ⟨i', w'⟩))) h
  all_goals simp only [setupEval, Prod.mk.injEq, oneHot_eq_iff, oneHot_ne_zero,
    zero_ne_oneHot, false_and, and_false, true_and, and_true] at h
  · exact congrArg Sum.inl (Subtype.ext h)
  · obtain ⟨hm, hi⟩ := h
    subst i'
    cases Subtype.ext hm
    rfl
  · exact (hJ i' (h.2.2.symm ▸ w'.property)).elim
  · obtain ⟨hm, hj⟩ := h
    subst j'
    cases Subtype.ext hm
    rfl
  · exact (hJ i (h.2.2 ▸ w.property)).elim
  · obtain ⟨hi, hw⟩ := h
    subst i'
    cases Subtype.ext hw
    rfl

private lemma setupPoints_fst_ne_zero {p d : ℕ} (J : Fin p → Finset (Fin d → F))
    {x : Config p d} (h : x ∈ setupPoints J) : x.1 ≠ 0 := by
  have hAnchor {m} (hm : m ∈ anchor) : m ≠ 0 :=
    fun eq => zero_not_mem_anchor (eq ▸ hm)
  rcases (mem_setupPoints J x).mp h with (⟨m, hm, rfl⟩ | ⟨i, m, hm, rfl⟩ |
      ⟨j, m, hm, rfl⟩ | ⟨i, w, hw, rfl⟩)
  · exact hAnchor hm
  · exact hAnchor (pinA_subset_anchor hm)
  · exact hAnchor (pinB_subset_anchor hm)
  · exact cMat_ne_zero

lemma zero_not_mem_setupPoints {p d : ℕ} (J : Fin p → Finset (Fin d → F)) :
    0 ∉ setupPoints J :=
  fun h => setupPoints_fst_ne_zero J h rfl

lemma requestPoint_not_mem_setupPoints {p d : ℕ} (J : Fin p → Finset (Fin d → F))
    (t : Fin d → F) (i : Fin p) : requestPoint t i ∉ setupPoints J :=
  fun h => setupPoints_fst_ne_zero J h rfl

lemma card_setupPoints {p d : ℕ} (J : Fin p → Finset (Fin d → F))
    (hJ : ∀ i, 0 ∉ J i) : (setupPoints J).card = 10+6*(p+d)+(∑ i, (J i).card) := by
  rw [setupPoints, Finset.card_image_of_injective _ (setupEval_injective J hJ), Finset.card_univ]
  unfold SetupIndex
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin,
    Fintype.card_sigma, card_anchor, card_pinA, card_pinB]
  omega

lemma finrank_config (p d : ℕ) : Module.finrank F (Config p d) = 4+p+d := by
  simp [Config, Module.finrank_prod, Module.finrank_matrix]
  omega

private theorem binarySeparation {d : ℕ} (S : Set (Fin d → ZMod 2))
    (t : Fin d → ZMod 2) :
    t ∉ Submodule.span (ZMod 2) S ↔
      ∃ Y : (Fin d → ZMod 2) →ₗ[ZMod 2] ZMod 2, Y t = 1 ∧ ∀ s ∈ S, Y s = 0 := by
  constructor
  · intro ht
    obtain ⟨Y, hYt, hYmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem ht inferInstance
    refine ⟨Y, ?_, ?_⟩
    · have h : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
      exact h (Y t) hYt
    · intro s hs
      have hmem : Y s ∈ (Submodule.span (ZMod 2) S).map Y :=
        Submodule.mem_map_of_mem (Submodule.subset_span hs)
      simpa [hYmap] using hmem
  · rintro ⟨Y, hYt, hYzero⟩ ht
    have hle : Submodule.span (ZMod 2) S ≤ LinearMap.ker Y :=
      Submodule.span_le.mpr fun s hs => LinearMap.mem_ker.mpr (hYzero s hs)
    exact one_ne_zero (hYt.symm.trans (LinearMap.mem_ker.mp (hle ht)))

private def anchorIn (p d : ℕ) : V →ₗ[F] Config p d :=
  LinearMap.inl F V ((Fin p → F) × (Fin d → F))

private def dataIn (p d : ℕ) : (Fin d → F) →ₗ[F] Config p d :=
  (LinearMap.inr F V ((Fin p → F) × (Fin d → F))).comp
    (LinearMap.inr F (Fin p → F) (Fin d → F))

private theorem data_basis_apply {d : ℕ} (j : Fin d) :
    Pi.basisFun F (Fin d) j = oneHot j := by
  simp [oneHot, Pi.basisFun_apply]

private theorem prod_bit_eq_one (b c : F) : b * c = 1 ↔ b = 1 ∧ c = 1 := by
  revert b c
  decide

private theorem gadget_iff {p d : ℕ} (t : Fin d → F) (ht : t ≠ 0)
    (J : Fin p → Finset (Fin d → F)) (I : Finset (Fin p)) :
    (∃ L : Config p d →ₗ[F] V,
      ∀ w ∈ setupPoints J ∪ I.image (requestPoint t), quad (L w) = 1) ↔
      t ∉ Submodule.span F (↑(I.biUnion J) : Set (Fin d → F)) := by
  classical
  constructor
  · rintro ⟨L, hL⟩
    by_cases hI : I.Nonempty
    · let A := L.comp (anchorIn p d)
      have hA : ∀ a ∈ anchor, quad (A a) = 1 := by
        intro a ha
        exact hL _ (Finset.mem_union_left _ ((mem_setupPoints J _).2 (Or.inl ⟨a, ha, rfl⟩)))
      have hport (i : Fin p) : ∃ x : F, L (0, oneHot i, 0) = x • A aMat := by
        apply (pinA_iff A hA _).1
        intro a ha
        have h := hL (a, oneHot i, 0)
          (Finset.mem_union_left _ ((mem_setupPoints J _).2 (Or.inr (Or.inl ⟨i, a, ha, rfl⟩))))
        rw [show A a = L (a, 0, 0) from rfl, ← map_add]
        have hsum : ((0, oneHot i, 0) : Config p d) + (a, 0, 0) = (a, oneHot i, 0) := by
          simp [Prod.mk_add_mk]
        rw [hsum]
        exact h
      have hdata (j : Fin d) : ∃ y : F, L (0, 0, oneHot j) = y • A bMat := by
        apply (pinB_iff A hA _).1
        intro a ha
        have h := hL (a, 0, oneHot j)
          (Finset.mem_union_left _
            ((mem_setupPoints J _).2 (Or.inr (Or.inr (Or.inl ⟨j, a, ha, rfl⟩)))))
        rw [show A a = L (a, 0, 0) from rfl, ← map_add]
        have hsum : ((0, 0, oneHot j) : Config p d) + (a, 0, 0) = (a, 0, oneHot j) := by
          simp [Prod.mk_add_mk]
        rw [hsum]
        exact h
      choose x hx using hport
      choose y hy using hdata
      let Y := (Pi.basisFun F (Fin d)).constr F y
      have hY : ∀ w, L (0, 0, w) = Y w • A bMat := by
        have hmap : L.comp (dataIn p d) = Y.smulRight (A bMat) := by
          apply (Pi.basisFun F (Fin d)).ext
          intro j
          change L (0, 0, Pi.basisFun F (Fin d) j) =
            Y (Pi.basisFun F (Fin d) j) • A bMat
          rw [show Y (Pi.basisFun F (Fin d) j) = y j from (Pi.basisFun F (Fin d)).constr_basis _ _ _,
            data_basis_apply, hy]
        exact LinearMap.congr_fun hmap
      have hval (a : V) (i : Fin p) (w : Fin d → F) :
          quad (L (a, oneHot i, w)) = quad (a + (x i • aMat + Y w • bMat)) := by
        calc
          _ = quad (A (a + (x i • aMat + Y w • bMat))) := by
            congr 1
            have hsum : ((a, 0, 0) : Config p d) + ((0, oneHot i, 0) + (0, 0, w)) =
                (a, oneHot i, w) := by simp [Prod.mk_add_mk]
            rw [← hsum]
            simp only [map_add, map_smul, hx, hY]
            rfl
          _ = _ := quad_map_eq A hA _
      have hrequest (i : Fin p) (hi : i ∈ I) : x i = 1 ∧ Y t = 1 := by
        have h := hL (requestPoint t i) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi))
        change quad (L (0, oneHot i, t)) = 1 at h
        rw [hval, zero_add, quad_and] at h
        exact (prod_bit_eq_one _ _).mp h
      obtain ⟨i, hi⟩ := hI
      apply (binarySeparation _ _).mpr
      refine ⟨Y, (hrequest i hi).2, ?_⟩
      intro w hw
      obtain ⟨j, hj, hwj⟩ := Finset.mem_biUnion.mp (show w ∈ I.biUnion J from hw)
      have h := hL (cMat, oneHot j, w) (Finset.mem_union_left _
        ((mem_setupPoints J _).2 (Or.inr (Or.inr (Or.inr ⟨j, w, hwj, rfl⟩)))))
      rw [hval, quad_nand, (hrequest j hj).1, one_mul] at h
      exact add_eq_left.mp h
    · have hI0 := Finset.not_nonempty_iff_eq_empty.mp hI
      simpa [hI0] using ht
  · intro hspan
    obtain ⟨Y, hYt, hY⟩ := (binarySeparation _ _).mp hspan
    let signal (i : Fin p) : F := if i ∈ I then 1 else 0
    let X := (Pi.basisFun F (Fin p)).constr F signal
    have hX (i : Fin p) : X (oneHot i) = signal i := by
      rw [← data_basis_apply]
      exact (Pi.basisFun F (Fin p)).constr_basis _ _ _
    let L : Config p d →ₗ[F] V :=
      LinearMap.fst F V ((Fin p → F) × (Fin d → F)) +
      (((X.smulRight aMat).comp (LinearMap.fst F (Fin p → F) (Fin d → F))) +
        ((Y.smulRight bMat).comp (LinearMap.snd F (Fin p → F) (Fin d → F)))).comp
        (LinearMap.snd F V ((Fin p → F) × (Fin d → F)))
    have hval (a : V) (x : Fin p → F) (w : Fin d → F) :
        L (a, x, w) = a + (X x • aMat + Y w • bMat) := rfl
    have hid : ∀ a ∈ anchor, quad (LinearMap.id (R := F) (M := V) a) = 1 :=
      fun a ha => (mem_anchor a).mp ha
    refine ⟨L, fun w hw => ?_⟩
    rcases Finset.mem_union.mp hw with hs | hr
    · rcases (mem_setupPoints J w).mp hs with ⟨a, ha, rfl⟩ |
        ⟨i, a, ha, rfl⟩ | ⟨j, a, ha, rfl⟩ | ⟨i, v, hv, rfl⟩
      · simpa [hval] using (mem_anchor a).mp ha
      · rw [hval, hX, map_zero, zero_smul, add_zero, add_comm]
        exact (pinA_iff LinearMap.id hid _).2 ⟨signal i, rfl⟩ a ha
      · rw [hval, map_zero, zero_smul, zero_add, add_comm]
        exact (pinB_iff LinearMap.id hid _).2 ⟨Y (oneHot j), rfl⟩ a ha
      · rw [hval, hX, quad_nand]
        by_cases hi : i ∈ I
        · have hv' : v ∈ I.biUnion J := Finset.mem_biUnion.mpr ⟨i, hi, hv⟩
          simp [hY v hv']
        · simp [signal, hi]
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
      change quad (L (0, oneHot i, t)) = 1
      rw [hval, zero_add, hX, quad_and, hYt]
      simp [signal, hi]

private theorem determinant_iff (A : V) : (1 + A).det = 0 ↔ quad A = 1 := by
  have neg_eq (x : F) : -x = x := by revert x; decide
  have h : (1 + A).det = 1 + quad A := by
    rw [Matrix.det_fin_two]
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    simp [Matrix.add_apply, h01, Ne.symm h01, sub_eq_add_neg, neg_eq, quad]
    ring
  rw [h]
  have h₂ : ∀ x : F, 1 + x = 0 ↔ x = 1 := by decide
  exact h₂ _

private def fieldMatrix {K : Type} [Field K] [Algebra F K]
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

private theorem translate_points {K : Type} [Field K] [DecidableEq K] [Algebra F K]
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

private theorem batchEncoding {K : Type} [Field K] [DecidableEq K] [Algebra F K]
    [FiniteDimensional F K] (hOdd : Module.finrank F K % 2 = 1)
    (p d : ℕ) (hsize : 2*(4+p+d) ≤ Module.finrank F K)
    (t : Fin d → F) (ht : t ≠ 0) :
    ∃ Q : Fin p → K, Function.Injective Q ∧ (∀ i, Q i ≠ 0) ∧
      ∀ J : Fin p → Finset (Fin d → F), (∀ i, 0 ∉ J i) →
        ∃ Z : Finset K, (0 : K) ∉ Z ∧ (∀ i, Q i ∉ Z) ∧
          Z.card = 10 + 6*(p+d) + (∑ i, (J i).card) ∧
          ∀ (basis : Module.Basis (Fin (Module.finrank F K)) F K) (bit : K →ₗ[F] F),
            bit ≠ 0 → ∀ I : Finset (Fin p),
              (circuitServes basis bit (Z ∪ I.image Q) ↔
                t ∉ Submodule.span F (↑(I.biUnion J) : Set (Fin d → F))) := by
  have hsize' : 2 * Module.finrank F (Config p d) ≤ Module.finrank F K := by
    rw [finrank_config]
    exact hsize
  obtain ⟨E, hE, hInterpolation⟩ := fieldEmbedding (K := K) hsize'
  let encode (w : Config p d) : K := (E w)⁻¹
  have hinj : Function.Injective encode := inv_injective.comp hE
  have hzero : encode 0 = 0 := by simp [encode]
  have hnonzero {w : Config p d} (hw : w ≠ 0) : encode w ≠ 0 :=
    fun h => hw (hinj (h.trans hzero.symm))
  refine ⟨encode ∘ requestPoint t, hinj.comp (requestPoint_injective t),
    fun i => hnonzero (requestPoint_ne_zero t i), fun J hJ => ?_⟩
  let Z := (setupPoints J).image encode
  have hZ : (0 : K) ∉ Z := by
    intro hz
    obtain ⟨w, hw, hz⟩ := Finset.mem_image.mp hz
    exact zero_not_mem_setupPoints J (hinj (hz.trans hzero.symm) ▸ hw)
  refine ⟨Z, hZ, ?_, ?_, fun basis bit hbit I => ?_⟩
  · intro i hi
    obtain ⟨w, hw, he⟩ := Finset.mem_image.mp hi
    exact requestPoint_not_mem_setupPoints J t i (hinj he ▸ hw)
  · change ((setupPoints J).image encode).card = _
    rw [Finset.card_image_of_injective _ hinj, card_setupPoints J hJ]
  · have hY : (0 : K) ∉ Z ∪ I.image (encode ∘ requestPoint t) := by
      intro h
      rcases Finset.mem_union.mp h with h | h
      · exact hZ h
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
        exact hnonzero (requestPoint_ne_zero t i) hi
    have hEq : Z ∪ I.image (encode ∘ requestPoint t) =
        (setupPoints J ∪ I.image (requestPoint t)).image encode := by
      rw [Finset.image_union, Finset.image_image]
    rw [hEq] at hY ⊢
    exact (translate_points basis bit hbit hOdd E hInterpolation _ hY).trans
      (gadget_iff t ht J I)

end PEqualNP.Outside.L_meta_59387

theorem PEqualNP.Outside.L_meta_59387 : (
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
  k % 2 = 1 → ∀ p d : ℕ, 2*(4+p+d) ≤ k →
    ∀ t : Fin d → F, t ≠ 0 →
      ∃ Q : Fin p → K, Function.Injective Q ∧ (∀ i, Q i ≠ 0) ∧
        ∀ J : Fin p → Finset (Fin d → F), (∀ i, 0 ∉ J i) →
          ∃ Z : Finset K, (0 : K) ∉ Z ∧ (∀ i, Q i ∉ Z) ∧
            Z.card = 10+6*(p+d)+(∑ i, (J i).card) ∧
            ∀ (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F), bit ≠ 0 →
              ∀ I : Finset (Fin p),
                (serves basis bit (Z ∪ I.image Q) ↔
                  t ∉ Submodule.span F (↑(I.biUnion J) : Set (Fin d → F)))
) := by
  intro nonlinear depths fits F K _ _ _ _ k serves hOdd p d hsize t ht
  exact PEqualNP.Outside.L_meta_59387.batchEncoding hOdd p d hsize t ht

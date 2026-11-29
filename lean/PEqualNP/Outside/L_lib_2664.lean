import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Logic.Equiv.Option
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace PEqualNP.Outside.L_lib_2664_aux
open Finset

-- The balanced-principal-minor criterion is adapted from L-lib-2663.

private abbrev Pos (a b : ℕ) := Sum (Fin a) (Fin b)

private noncomputable def leftSet {a b : ℕ} (S : Finset (Pos a b)) : Finset (Fin a) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  univ.filter fun i => Sum.inl i ∈ S

private noncomputable def rightSet {a b : ℕ} (S : Finset (Pos a b)) : Finset (Fin b) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  univ.filter fun j => Sum.inr j ∈ S

private lemma memLeft {a b : ℕ} {S : Finset (Pos a b)} {i : Fin a} :
    i ∈ leftSet S ↔ Sum.inl i ∈ S := by classical simp [leftSet]

private lemma memRight {a b : ℕ} {S : Finset (Pos a b)} {i : Fin b} :
    i ∈ rightSet S ↔ Sum.inr i ∈ S := by classical simp [rightSet]

private def Tested {K : Type} [Field K] {a b : ℕ} (C : Matrix (Pos a b) (Pos a b) K) : Prop :=
  ∀ S : Finset (Pos a b),
    Matrix.det (C.submatrix (fun z : ↥S => z.val) (fun z : ↥S => z.val)) ≠ 0 ↔
      (leftSet S).card = (rightSet S).card

private def Total {K : Type} [Field K] {a b : ℕ} (C : Matrix (Fin a) (Fin b) K) : Prop :=
  ∀ (k : ℕ) (u : Fin k → Fin a) (v : Fin k → Fin b),
    Function.Injective u → Function.Injective v → Matrix.det (C.submatrix u v) ≠ 0

private lemma detImage {U W K : Type*} [Fintype U] [DecidableEq U] [DecidableEq W] [Field K]
    (C : Matrix W W K) (f : U → W) (hf : Function.Injective f) :
    let S := (univ : Finset U).image f
    (C.submatrix f f).det =
      (C.submatrix (fun z : ↥S => z.val) (fun z : ↥S => z.val)).det := by
  classical
  let S := (univ : Finset U).image f
  let g (u : U) : ↥S := ⟨f u, mem_image_of_mem f (mem_univ u)⟩
  have hg : Function.Bijective g := by
    constructor
    · intro x y h
      exact hf (congrArg Subtype.val h)
    · intro z
      obtain ⟨j, _, hj⟩ := mem_image.mp z.property
      exact ⟨j, Subtype.ext hj⟩
  let e : U ≃ ↥S := Equiv.ofBijective g hg
  exact Matrix.det_submatrix_equiv_self e
    (C.submatrix (fun z : ↥S => z.val) (fun z : ↥S => z.val))

private lemma tested_image {U : Type*} {K : Type} [Fintype U] [DecidableEq U] [Field K] {a b : ℕ}
    {C : Matrix (Pos a b) (Pos a b) K} (H : Tested C) (f : U → Pos a b)
    (hf : Function.Injective f) :
    (C.submatrix f f).det ≠ 0 ↔
      (leftSet (univ.image f)).card = (rightSet (univ.image f)).card := by
  classical
  rw [detImage C f hf]
  exact H _

private lemma image_one {A : Type*} [DecidableEq A] (a : A) :
    (univ : Finset (Fin 1)).image (![a] : Fin 1 → A) = {a} := by
  ext x
  simp [Finset.mem_image, eq_comm]

private lemma image_two {A : Type*} [DecidableEq A] (a b : A) :
    (univ : Finset (Fin 2)).image (![a,b] : Fin 2 → A) = {a,b} := by
  ext x
  simp [Finset.mem_image, Fin.exists_fin_succ, eq_comm]

private lemma image_three {A : Type*} [DecidableEq A] (a b c : A) :
    (univ : Finset (Fin 3)).image (![a,b,c] : Fin 3 → A) = {a,b,c} := by
  ext x
  simp [Finset.mem_image, Fin.exists_fin_succ, eq_comm]

private lemma inj_one {A : Type*} (a : A) : Function.Injective (![a] : Fin 1 → A) :=
  fun _ _ _ => Subsingleton.elim _ _

private lemma inj_two {A : Type*} {a b : A} (h : a ≠ b) :
    Function.Injective (![a,b] : Fin 2 → A) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

private lemma inj_three {A : Type*} {a b c : A} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Function.Injective (![a,b,c] : Fin 3 → A) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

private lemma left_inl_one {a b : ℕ} (i : Fin a) :
    leftSet ({Sum.inl i} : Finset (Pos a b)) = {i} := by
  ext j
  simp [memLeft]

private lemma right_inl_one {a b : ℕ} (i : Fin a) :
    rightSet ({Sum.inl i} : Finset (Pos a b)) = ∅ := by
  ext j
  simp [memRight]

private lemma left_inr_one {a b : ℕ} (i : Fin b) :
    leftSet ({Sum.inr i} : Finset (Pos a b)) = ∅ := by
  ext j
  simp [memLeft]

private lemma right_inr_one {a b : ℕ} (i : Fin b) :
    rightSet ({Sum.inr i} : Finset (Pos a b)) = {i} := by
  ext j
  simp [memRight]

private lemma diagonal_left {K : Type} [Field K] {a b : ℕ} {C : Matrix (Pos a b) (Pos a b) K}
    (H : Tested C) (i : Fin a) : C (Sum.inl i) (Sum.inl i) = 0 := by
  classical
  let f : Fin 1 → Pos a b := ![Sum.inl i]
  have h := tested_image H f (inj_one (Sum.inl i))
  rw [Matrix.det_fin_one] at h
  by_contra hn
  have hc := h.mp hn
  simpa [f, image_one, left_inl_one, right_inl_one] using hc

private lemma diagonal_right {K : Type} [Field K] {a b : ℕ} {C : Matrix (Pos a b) (Pos a b) K}
    (H : Tested C) (i : Fin b) : C (Sum.inr i) (Sum.inr i) = 0 := by
  classical
  let f : Fin 1 → Pos a b := ![Sum.inr i]
  have h := tested_image H f (inj_one (Sum.inr i))
  rw [Matrix.det_fin_one] at h
  by_contra hn
  have hc := h.mp hn
  simpa [f, image_one, left_inr_one, right_inr_one] using hc

private lemma crossing {K : Type} [Field K] {a b : ℕ} {C : Matrix (Pos a b) (Pos a b) K}
    (H : Tested C) (i : Fin a) (j : Fin b) :
    C (Sum.inl i) (Sum.inr j) ≠ 0 ∧ C (Sum.inr j) (Sum.inl i) ≠ 0 := by
  classical
  let f : Fin 2 → Pos a b := ![Sum.inl i, Sum.inr j]
  have h := tested_image H f (inj_two (by simp : (Sum.inl i : Pos a b) ≠ Sum.inr j))
  have hL : leftSet ({Sum.inl i,Sum.inr j} : Finset (Pos a b)) = {i} := by
    ext x; simp [memLeft]
  have hR : rightSet ({Sum.inl i,Sum.inr j} : Finset (Pos a b)) = {j} := by
    ext x; simp [memRight]
  have hn := h.mpr (by simp [f, image_two, hL, hR])
  rw [Matrix.det_fin_two] at hn
  have hprod : -(C (Sum.inl i) (Sum.inr j) * C (Sum.inr j) (Sum.inl i)) ≠ 0 := by
    simpa [f, Matrix.submatrix_apply, diagonal_left H, diagonal_right H] using hn
  exact mul_ne_zero_iff.mp (fun hz => hprod (by simp [hz]))

private lemma left_pair {K : Type} [Field K] {a b : ℕ} {C : Matrix (Pos a b) (Pos a b) K}
    (H : Tested C) {i j : Fin a} (hij : i ≠ j) :
    C (Sum.inl i) (Sum.inl j) * C (Sum.inl j) (Sum.inl i) = 0 := by
  classical
  let f : Fin 2 → Pos a b := ![Sum.inl i, Sum.inl j]
  have h := tested_image H f (inj_two (by simpa using hij : (Sum.inl i : Pos a b) ≠ Sum.inl j))
  have hL : leftSet ({Sum.inl i,Sum.inl j} : Finset (Pos a b)) = {i,j} := by
    ext x; simp [memLeft]
  have hR : rightSet ({Sum.inl i,Sum.inl j} : Finset (Pos a b)) = ∅ := by
    ext x; simp [memRight]
  have hzero : (C.submatrix f f).det = 0 := by
    by_contra hn
    have ht := h.mp hn
    simpa [f, image_two, hL, hR, Finset.card_pair hij] using ht
  rw [Matrix.det_fin_two] at hzero
  simpa [f, Matrix.submatrix_apply, diagonal_left H] using hzero

private lemma right_pair {K : Type} [Field K] {a b : ℕ} {C : Matrix (Pos a b) (Pos a b) K}
    (H : Tested C) {i j : Fin b} (hij : i ≠ j) :
    C (Sum.inr i) (Sum.inr j) * C (Sum.inr j) (Sum.inr i) = 0 := by
  classical
  let f : Fin 2 → Pos a b := ![Sum.inr i, Sum.inr j]
  have h := tested_image H f (inj_two (by simpa using hij : (Sum.inr i : Pos a b) ≠ Sum.inr j))
  have hL : leftSet ({Sum.inr i,Sum.inr j} : Finset (Pos a b)) = ∅ := by
    ext x; simp [memLeft]
  have hR : rightSet ({Sum.inr i,Sum.inr j} : Finset (Pos a b)) = {i,j} := by
    ext x; simp [memRight]
  have hzero : (C.submatrix f f).det = 0 := by
    by_contra hn
    have ht := h.mp hn
    simpa [f, image_two, hL, hR, Finset.card_pair hij] using ht
  rw [Matrix.det_fin_two] at hzero
  simpa [f, Matrix.submatrix_apply, diagonal_right H] using hzero

private lemma left_zero {K : Type} [Field K] {a b : ℕ} {C : Matrix (Pos a b) (Pos a b) K}
    (H : Tested C) (hb : 0 < b) (i j : Fin a) : C (Sum.inl i) (Sum.inl j) = 0 := by
  classical
  by_cases hij : i = j
  · subst j; exact diagonal_left H i
  by_contra hArc
  have hBack : C (Sum.inl j) (Sum.inl i) = 0 :=
    (mul_eq_zero.mp (left_pair H hij)).resolve_left hArc
  let y : Fin b := ⟨0,hb⟩
  let f : Fin 3 → Pos a b := ![Sum.inl i, Sum.inl j, Sum.inr y]
  have h := tested_image H f (inj_three
    (by simpa using hij : (Sum.inl i : Pos a b) ≠ Sum.inl j)
    (by simp : (Sum.inl i : Pos a b) ≠ Sum.inr y)
    (by simp : (Sum.inl j : Pos a b) ≠ Sum.inr y))
  have hL : leftSet ({Sum.inl i,Sum.inl j,Sum.inr y} : Finset (Pos a b)) = {i,j} := by
    ext x; simp [memLeft]
  have hR : rightSet ({Sum.inl i,Sum.inl j,Sum.inr y} : Finset (Pos a b)) = {y} := by
    ext x; simp [memRight]
  have hprod : C (Sum.inl i) (Sum.inl j) * C (Sum.inl j) (Sum.inr y) *
      C (Sum.inr y) (Sum.inl i) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hArc (crossing H j y).1) (crossing H i y).2
  have hdet : (C.submatrix f f).det ≠ 0 := by
    rw [Matrix.det_fin_three]
    simpa [f, Matrix.submatrix_apply, diagonal_left H, diagonal_right H, hBack] using hprod
  have ht := h.mp hdet
  simpa [f, image_three, hL, hR, Finset.card_pair hij] using ht

private lemma right_zero {K : Type} [Field K] {a b : ℕ} {C : Matrix (Pos a b) (Pos a b) K}
    (H : Tested C) (ha : 0 < a) (i j : Fin b) : C (Sum.inr i) (Sum.inr j) = 0 := by
  classical
  by_cases hij : i = j
  · subst j; exact diagonal_right H i
  by_contra hArc
  have hBack : C (Sum.inr j) (Sum.inr i) = 0 :=
    (mul_eq_zero.mp (right_pair H hij)).resolve_left hArc
  let y : Fin a := ⟨0,ha⟩
  let f : Fin 3 → Pos a b := ![Sum.inr i, Sum.inr j, Sum.inl y]
  have h := tested_image H f (inj_three
    (by simpa using hij : (Sum.inr i : Pos a b) ≠ Sum.inr j)
    (by simp : (Sum.inr i : Pos a b) ≠ Sum.inl y)
    (by simp : (Sum.inr j : Pos a b) ≠ Sum.inl y))
  have hL : leftSet ({Sum.inr i,Sum.inr j,Sum.inl y} : Finset (Pos a b)) = {y} := by
    ext x; simp [memLeft]
  have hR : rightSet ({Sum.inr i,Sum.inr j,Sum.inl y} : Finset (Pos a b)) = {i,j} := by
    ext x; simp [memRight]
  have hprod : C (Sum.inr i) (Sum.inr j) * C (Sum.inr j) (Sum.inl y) *
      C (Sum.inl y) (Sum.inr i) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hArc (crossing H y j).2) (crossing H y i).1
  have hdet : (C.submatrix f f).det ≠ 0 := by
    rw [Matrix.det_fin_three]
    simpa [f, Matrix.submatrix_apply, diagonal_left H, diagonal_right H, hBack] using hprod
  have ht := h.mp hdet
  simpa [f, image_three, hL, hR, Finset.card_pair hij] using ht

private lemma block_det {I K : Type*} [Fintype I] [DecidableEq I] [Field K]
    (A B : Matrix I I K) :
    (Matrix.fromBlocks 0 A B 0).det ≠ 0 ↔ A.det ≠ 0 ∧ B.det ≠ 0 := by
  classical
  let σ : Equiv.Perm (I ⊕ I) := Equiv.sumComm I I
  have he : (Matrix.fromBlocks 0 A B 0).submatrix id σ = Matrix.fromBlocks A 0 0 B := by
    ext i j
    cases i <;> cases j <;> rfl
  have hp := Matrix.det_permute' σ (Matrix.fromBlocks 0 A B 0)
  rw [he, Matrix.det_fromBlocks_zero₂₁] at hp
  have hn : ((Equiv.Perm.sign σ : ℤ) : K) ≠ 0 :=
    (Units.map (Int.castRingHom K).toMonoidHom (Equiv.Perm.sign σ)).ne_zero
  rw [← mul_ne_zero_iff, hp, mul_ne_zero_iff]
  simp [hn]

private lemma cross_det {I W K : Type*} [Fintype I] [DecidableEq I] [Field K]
    (C : Matrix W W K) (f g : I → W)
    (hF : ∀ i j, C (f i) (f j) = 0) (hG : ∀ i j, C (g i) (g j) = 0) :
    (C.submatrix (Sum.elim f g) (Sum.elim f g)).det ≠ 0 ↔
      (C.submatrix f g).det ≠ 0 ∧ (C.submatrix g f).det ≠ 0 := by
  have he : C.submatrix (Sum.elim f g) (Sum.elim f g) =
      Matrix.fromBlocks 0 (C.submatrix f g) (C.submatrix g f) 0 := by
    ext i j
    cases i <;> cases j
    · exact hF _ _
    · rfl
    · rfl
    · exact hG _ _
  rw [he]
  exact block_det _ _

private lemma card_of_det {A B K : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Field K]
    (C : Matrix (A ⊕ B) (A ⊕ B) K)
    (hA : ∀ i j : A, C (Sum.inl i) (Sum.inl j) = 0)
    (hB : ∀ i j : B, C (Sum.inr i) (Sum.inr j) = 0) :
    C.det ≠ 0 → Fintype.card A = Fintype.card B := by
  classical
  intro hdet
  by_contra hn
  apply hdet
  rw [Matrix.det_apply]
  apply Finset.sum_eq_zero
  intro σ _
  have hex : ∃ i, C (σ i) i = 0 := by
    by_contra hnone
    have hleft (i : A) : ∃ j : B, σ (Sum.inl i) = Sum.inr j := by
      cases hz : σ (Sum.inl i) with
      | inl j => exact False.elim (hnone ⟨Sum.inl i, by rw [hz]; exact hA j i⟩)
      | inr j => exact ⟨j, by simp [hz]⟩
    have hright (i : B) : ∃ j : A, σ (Sum.inr i) = Sum.inl j := by
      cases hz : σ (Sum.inr i) with
      | inl j => exact ⟨j, by simp [hz]⟩
      | inr j => exact False.elim (hnone ⟨Sum.inr i, by rw [hz]; exact hB j i⟩)
    let f (i : A) : B := (hleft i).choose
    let g (i : B) : A := (hright i).choose
    have hf : Function.Injective f := by
      intro i j h
      exact Sum.inl.inj (σ.injective ((hleft i).choose_spec.trans
        ((congrArg Sum.inr h).trans (hleft j).choose_spec.symm)))
    have hg : Function.Injective g := by
      intro i j h
      exact Sum.inr.inj (σ.injective ((hright i).choose_spec.trans
        ((congrArg Sum.inl h).trans (hright j).choose_spec.symm)))
    exact hn (le_antisymm (Fintype.card_le_of_injective f hf) (Fintype.card_le_of_injective g hg))
  obtain ⟨i, hi⟩ := hex
  have hz : (∏ j : A ⊕ B, C (σ j) j) = 0 :=
    Finset.prod_eq_zero (f := fun j => C (σ j) j) (mem_univ i) hi
  rw [hz, smul_zero]

private lemma total_blocks {K : Type} [Field K] {a b : ℕ} {C : Matrix (Pos a b) (Pos a b) K}
    (H : Tested C) (hA : ∀ i j, C (Sum.inl i) (Sum.inl j) = 0)
    (hB : ∀ i j, C (Sum.inr i) (Sum.inr j) = 0) :
    Total (C.submatrix Sum.inl Sum.inr) ∧ Total (C.submatrix Sum.inr Sum.inl) := by
  classical
  have test (k : ℕ) (u : Fin k → Fin a) (v : Fin k → Fin b)
      (hu : Function.Injective u) (hv : Function.Injective v) :
      (C.submatrix (Sum.inl ∘ u) (Sum.inr ∘ v)).det ≠ 0 ∧
      (C.submatrix (Sum.inr ∘ v) (Sum.inl ∘ u)).det ≠ 0 := by
    let f : Fin k ⊕ Fin k → Pos a b := Sum.elim (Sum.inl ∘ u) (Sum.inr ∘ v)
    have hf : Function.Injective f := by
      intro i j h
      cases i with
      | inl i =>
        cases j with
        | inl j => exact congrArg Sum.inl (hu (Sum.inl.inj h))
        | inr j =>
          change Sum.inl (u i) = Sum.inr (v j) at h
          cases h
      | inr i =>
        cases j with
        | inl j =>
          change Sum.inr (v i) = Sum.inl (u j) at h
          cases h
        | inr j => exact congrArg Sum.inr (hv (Sum.inr.inj h))
    let T := univ.image f
    have hL : leftSet T = univ.image u := by
      ext i
      simp [memLeft, T, f, Finset.mem_image, Sum.exists]
    have hR : rightSet T = univ.image v := by
      ext j
      simp [memRight, T, f, Finset.mem_image, Sum.exists]
    have hn : (C.submatrix f f).det ≠ 0 := by
      apply (tested_image H f hf).mpr
      change (leftSet T).card = (rightSet T).card
      rw [hL, hR, Finset.card_image_of_injective _ hu, Finset.card_image_of_injective _ hv]
    exact (cross_det C _ _ (fun _ _ => hA _ _) (fun _ _ => hB _ _)).mp hn
  constructor
  · intro k u v hu hv
    exact (test k u v hu hv).1
  · intro k u v hu hv
    exact (test k v u hv hu).2

private noncomputable def splitSet {a b : ℕ} (T : Finset (Pos a b)) :
    (↥(leftSet T) ⊕ ↥(rightSet T)) ≃ ↥T := by
  classical
  let f : ↥(leftSet T) ⊕ ↥(rightSet T) → ↥T := Sum.elim
    (fun i => ⟨Sum.inl i.val, memLeft.mp i.property⟩)
    (fun j => ⟨Sum.inr j.val, memRight.mp j.property⟩)
  apply Equiv.ofBijective f
  constructor
  · intro i j h
    have he := congrArg Subtype.val h
    cases i with
    | inl i =>
      cases j with
      | inl j => exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj he))
      | inr j =>
        change Sum.inl i.val = Sum.inr j.val at he
        cases he
    | inr i =>
      cases j with
      | inl j =>
        change Sum.inr i.val = Sum.inl j.val at he
        cases he
      | inr j => exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj he))
  · intro z
    cases hz : z.val with
    | inl i =>
      have hi : i ∈ leftSet T := memLeft.mpr (by rw [← hz]; exact z.property)
      exact ⟨Sum.inl ⟨i,hi⟩, Subtype.ext hz.symm⟩
    | inr j =>
      have hj : j ∈ rightSet T := memRight.mpr (by rw [← hz]; exact z.property)
      exact ⟨Sum.inr ⟨j,hj⟩, Subtype.ext hz.symm⟩

private lemma tested_of_blocks {K : Type} [Field K] {a b : ℕ}
    (C : Matrix (Pos a b) (Pos a b) K)
    (hA : ∀ i j, C (Sum.inl i) (Sum.inl j) = 0)
    (hB : ∀ i j, C (Sum.inr i) (Sum.inr j) = 0)
    (hAB : Total (C.submatrix Sum.inl Sum.inr))
    (hBA : Total (C.submatrix Sum.inr Sum.inl)) : Tested C := by
  classical
  intro S
  let M := C.submatrix (fun i : ↥S => i.val) (fun j : ↥S => j.val)
  let e := splitSet S
  constructor
  · intro h
    have ht : (M.submatrix e e).det ≠ 0 := by rwa [Matrix.det_submatrix_equiv_self]
    have counts := card_of_det (M.submatrix e e)
      (fun i j => hA i.val j.val) (fun i j => hB i.val j.val) ht
    simpa only [Fintype.card_coe] using counts
  · intro hc
    let k := (leftSet S).card
    let eL : Fin k ≃ ↥(leftSet S) :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe (leftSet S))).symm
    let eR : Fin k ≃ ↥(rightSet S) :=
      (Fintype.equivFinOfCardEq ((Fintype.card_coe (rightSet S)).trans hc.symm)).symm
    let u (i : Fin k) := (eL i).val
    let v (j : Fin k) := (eR j).val
    have hu : Function.Injective u := fun _ _ h => eL.injective (Subtype.ext h)
    have hv : Function.Injective v := fun _ _ h => eR.injective (Subtype.ext h)
    let e' : (Fin k ⊕ Fin k) ≃ ↥S := (Equiv.sumCongr eL eR).trans e
    let f := Sum.elim (Sum.inl ∘ u) (Sum.inr ∘ v)
    have hmat : M.submatrix e' e' = C.submatrix f f := by
      ext i j
      cases i <;> cases j <;> rfl
    have hdet : (C.submatrix f f).det ≠ 0 :=
      (cross_det C _ _ (fun _ _ => hA _ _) (fun _ _ => hB _ _)).mpr
        ⟨hAB k u v hu hv, hBA k v u hv hu⟩
    have he := Matrix.det_submatrix_equiv_self e' M
    rw [hmat] at he
    change M.det ≠ 0
    rwa [← he]

lemma result {K : Type} [Field K] {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (C : Matrix (Pos a b) (Pos a b) K) :
    Tested C ↔ (∀ i j, C (Sum.inl i) (Sum.inl j) = 0) ∧
      (∀ i j, C (Sum.inr i) (Sum.inr j) = 0) ∧
      Total (C.submatrix Sum.inl Sum.inr) ∧ Total (C.submatrix Sum.inr Sum.inl) := by
  constructor
  · intro h
    have hL := left_zero h hb
    have hR := right_zero h ha
    exact ⟨hL, hR, total_blocks h hL hR⟩
  · rintro ⟨hL,hR,hLR,hRL⟩
    exact tested_of_blocks C hL hR hLR hRL

lemma det_ne_inst {I K : Type*} [Fintype I] [CommRing K]
    (A : Matrix I I K) (d₁ d₂ : DecidableEq I) :
    @Matrix.det I d₁ _ K _ A ≠ 0 ↔ @Matrix.det I d₂ _ K _ A ≠ 0 := by
  rw [Subsingleton.elim d₁ d₂]


-- The identity-row reduction is adapted from L-lib-2617.
private def pinned {I K : Type*} [DecidableEq I] [Field K] (base x : I → Bool)
    (C : Matrix I I K) : Matrix I I K :=
  fun i j => if x i = base i then (if i=j then 1 else 0) else C i j

private lemma det_pinned_minor {I K : Type*} [Fintype I] [DecidableEq I] [Field K]
    (base x : I → Bool) (C : Matrix I I K) :
    (pinned base x C).det =
      (C.submatrix (Subtype.val : {i // x i ≠ base i} → I) Subtype.val).det := by
  classical
  let P := fun i => x i ≠ base i
  let e := Equiv.sumCompl P
  let A := C.submatrix (Subtype.val : {i // P i} → I) (Subtype.val : {i // P i} → I)
  let B := C.submatrix (Subtype.val : {i // P i} → I)
    (Subtype.val : {i // ¬ P i} → I)
  have he : (pinned base x C).submatrix e e = Matrix.fromBlocks A B 0 1 := by
    ext i j
    cases i with
    | inl i =>
      have hi : x i.1 ≠ base i.1 := i.2
      cases j <;> simp [e,pinned,Matrix.submatrix_apply,Matrix.fromBlocks,A,B,hi]
    | inr i =>
      have hi : x i.1=base i.1 := not_not.mp i.2
      cases j with
      | inl j =>
        have hn : i.1 ≠ j.1 := fun h => j.2 (h ▸ hi)
        simp [e,pinned,Matrix.submatrix_apply,Matrix.fromBlocks,hi,hn]
      | inr j =>
        have hj : x j.1 = base j.1 := not_not.mp j.2
        by_cases h : i.1=j.1 <;>
          simp [e,pinned,Matrix.submatrix_apply,Matrix.fromBlocks,hi,hj,Matrix.one_apply,Subtype.ext_iff,h]
  rw [← Matrix.det_submatrix_equiv_self e (pinned base x C),he,Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one,mul_one]

private noncomputable def ones {I : Type*} [Fintype I] (x : I → Bool) : Finset I :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  univ.filter fun i => x i = true

private def baseline {m : ℕ} : Pos 2 m → Bool := Sum.elim (fun _ => true) (fun _ => false)

private noncomputable def changed {I : Type*} [Fintype I] (base x : I → Bool) : Finset I :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  univ.filter fun i => x i ≠ base i

private lemma mem_ones {I : Type*} [Fintype I] {x : I → Bool} {i : I} :
    i ∈ ones x ↔ x i = true := by
  classical
  simp [ones]

private lemma mem_changed {I : Type*} [Fintype I] {base x : I → Bool} {i : I} :
    i ∈ changed base x ↔ x i ≠ base i := by
  classical
  simp [changed]

private lemma ones_eq_two {m : ℕ} (x : Pos 2 m → Bool) :
    (ones x).card = 2 ↔
      (leftSet (changed baseline x)).card = (rightSet (changed baseline x)).card := by
  classical
  let S := changed baseline x
  have hL : leftSet (ones x) = univ \ leftSet S := by
    ext i
    rw [memLeft, Finset.mem_sdiff, memLeft, mem_ones, mem_changed]
    simp [baseline, Finset.mem_univ]
  have hR : rightSet (ones x) = rightSet S := by
    ext i
    rw [memRight, memRight, mem_ones, mem_changed]
    cases h : x (Sum.inr i) <;> simp [baseline, h]
  have hcard := Fintype.card_congr (splitSet (ones x))
  simp only [Fintype.card_sum, Fintype.card_coe] at hcard
  rw [hL, hR, Finset.card_sdiff_of_subset (Finset.subset_univ _), card_univ,
    Fintype.card_fin] at hcard
  have hbound : (leftSet S).card ≤ 2 := by
    simpa using Finset.card_le_univ (leftSet S)
  change (ones x).card = 2 ↔ (leftSet S).card = (rightSet S).card
  omega

private lemma ones_congr {I J : Type*} [Fintype I] [Fintype J] (e : I ≃ J) (x : J → Bool) :
    (ones (x ∘ e)).card = (ones x).card := by
  classical
  have he : (ones (x ∘ e)).map e.toEmbedding = ones x := by
    ext j
    constructor
    · intro hj
      obtain ⟨i, hi, h⟩ := Finset.mem_map.mp hj
      change e i = j at h
      have hi' : (x ∘ e) i = true := (mem_ones (x := x ∘ e) (i := i)).mp hi
      change x (e i) = true at hi'
      rw [h] at hi'
      exact mem_ones.mpr hi'
    · intro hj
      exact Finset.mem_map.mpr
        ⟨e.symm j, mem_ones.mpr (by simpa using mem_ones.mp hj), e.apply_symm_apply j⟩
  rw [← he, Finset.card_map]

private lemma det_changed {I K : Type*} [Fintype I] [DecidableEq I] [Field K]
    (base x : I → Bool) (C : Matrix I I K) :
    (pinned base x C).det =
      (C.submatrix (fun i : ↥(changed base x) => i.val)
        (fun j : ↥(changed base x) => j.val)).det := by
  classical
  rw [det_pinned_minor]
  let e : {i // x i ≠ base i} ≃ ↥(changed base x) :=
    Equiv.subtypeEquivRight (fun _ => mem_changed.symm)
  let M := C.submatrix (fun i : ↥(changed base x) => i.val) (fun j : ↥(changed base x) => j.val)
  change (M.submatrix e e).det = M.det
  exact Matrix.det_submatrix_equiv_self e M

private noncomputable def inputFor {I : Type*} (base : I → Bool) (S : Finset I) (i : I) : Bool :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  if i ∈ S then !base i else base i

private lemma changed_inputFor {I : Type*} [Fintype I] (base : I → Bool) (S : Finset I) :
    changed base (inputFor base S) = S := by
  classical
  ext i
  rw [mem_changed]
  by_cases hi : i ∈ S <;> cases hb : base i <;> simp [inputFor, hi, hb]

private abbrev selected {I K : Type*} (D : Bool → Matrix I I K) (x : I → Bool) :
    Matrix I I K := fun i j => D (x i) i j

private lemma selected_normalize {I K : Type*} [Fintype I] [DecidableEq I] [Field K]
    (D : Bool → Matrix I I K) (base : I → Bool)
    (hB : (selected D base).det ≠ 0) (x : I → Bool) :
    let B := selected D base
    let C := selected D (fun i => !base i) * B⁻¹
    (selected D x).det ≠ 0 ↔ (pinned base x C).det ≠ 0 := by
  classical
  let B := selected D base
  let C := selected D (fun i => !base i) * B⁻¹
  have hUnit : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
  have hInv : B⁻¹.det ≠ 0 := by
    intro h
    have hh := Matrix.det_nonsing_inv_mul_det B hUnit
    rw [h, zero_mul] at hh
    exact zero_ne_one hh
  have hMul : selected D x * B⁻¹ = pinned base x C := by
    ext i j
    by_cases hi : x i = base i
    · have heq : (selected D x * B⁻¹) i j = (B * B⁻¹) i j := by
        simp [Matrix.mul_apply, selected, B, hi]
      rw [heq, Matrix.mul_nonsing_inv B hUnit]
      simp [pinned, hi, Matrix.one_apply]
    · have hi' : x i = !base i := by
        cases hx : x i <;> cases hb : base i <;> simp_all
      have heq : (selected D x * B⁻¹) i j = C i j := by
        simp [C, Matrix.mul_apply, selected, hi']
      rw [heq]
      simp [pinned, hi]
  change (selected D x).det ≠ 0 ↔ (pinned base x C).det ≠ 0
  rw [← hMul, Matrix.det_mul]
  exact ⟨fun h => mul_ne_zero h hInv, fun h h0 => h (by rw [h0, zero_mul])⟩

private noncomputable def nonzeroValues (K : Type) [Field K] [Fintype K] : Finset K :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  univ.erase 0

private lemma mem_nonzeroValues {K : Type} [Field K] [Fintype K] (k : K) :
    k ∈ nonzeroValues K ↔ k ≠ 0 := by
  classical
  simp [nonzeroValues]

private lemma card_nonzeroValues (K : Type) [Field K] [Fintype K] :
    Fintype.card ↥(nonzeroValues K) = Fintype.card K - 1 := by
  classical
  rw [Fintype.card_coe]
  unfold nonzeroValues
  rw [Finset.card_erase_of_mem (mem_univ _), card_univ]

private lemma total_card {K : Type} [Field K] [Fintype K] {m : ℕ}
    (U : Matrix (Fin 2) (Fin m) K) (hU : Total U) :
    m ≤ Fintype.card K - 1 := by
  classical
  have hn (i : Fin 2) (j : Fin m) : U i j ≠ 0 := by
    simpa [Matrix.det_fin_one] using
      hU 1 (fun _ => i) (fun _ => j) (fun _ _ _ => Subsingleton.elim _ _)
        (fun _ _ _ => Subsingleton.elim _ _)
  let slope (j : Fin m) : ↥(nonzeroValues K) :=
    ⟨U 0 j / U 1 j, (mem_nonzeroValues _).mpr (div_ne_zero (hn 0 j) (hn 1 j))⟩
  have hinj : Function.Injective slope := by
    intro j l h
    by_contra hne
    have hq : U 0 j / U 1 j = U 0 l / U 1 l := congrArg Subtype.val h
    have hm := (div_eq_div_iff (hn 1 j) (hn 1 l)).mp hq
    have hd := hU 2 id (![j,l] : Fin 2 → Fin m) (fun _ _ h => h) (inj_two hne)
    apply hd
    rw [Matrix.det_fin_two]
    change U 0 j * U 1 l - U 0 l * U 1 j = 0
    exact sub_eq_zero.mpr hm
  have hc := Fintype.card_le_of_injective slope hinj
  rwa [Fintype.card_fin, card_nonzeroValues] at hc

private lemma total_of_card {K : Type} [Field K] [Fintype K] {m : ℕ}
    (h : m ≤ Fintype.card K - 1) : ∃ U : Matrix (Fin 2) (Fin m) K, Total U := by
  classical
  have hc : Fintype.card (Fin m) ≤ Fintype.card ↥(nonzeroValues K) := by
    simpa only [Fintype.card_fin, card_nonzeroValues] using h
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
  let s (j : Fin m) : K := (f j).val
  have hs : Function.Injective s :=
    fun _ _ h => f.injective (Subtype.ext h)
  have hs0 (j : Fin m) : s j ≠ 0 := (mem_nonzeroValues _).mp (f j).property
  let U : Matrix (Fin 2) (Fin m) K := fun i j => if i = 0 then s j else 1
  refine ⟨U, ?_⟩
  intro k u v hu hv
  have hk : k ≤ 2 := by simpa using Fintype.card_le_of_injective u hu
  rcases k with _ | k
  · simp [Matrix.det_isEmpty]
  rcases k with _ | k
  · rw [Matrix.det_fin_one]
    change (if u 0 = 0 then s (v 0) else 1) ≠ 0
    split
    · exact hs0 _
    · exact one_ne_zero
  have he : k = 0 := by omega
  subst k
  have hr : u 0 ≠ u 1 := fun hh => (by decide : (0 : Fin 2) ≠ 1) (hu hh)
  have hcol : s (v 0) ≠ s (v 1) :=
    fun hh => (by decide : (0 : Fin 2) ≠ 1) (hv (hs hh))
  rw [Matrix.det_fin_two]
  change U (u 0) (v 0) * U (u 1) (v 1) - U (u 0) (v 1) * U (u 1) (v 0) ≠ 0
  have hc (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> decide
  rcases hc (u 0) with h0 | h0 <;> rcases hc (u 1) with h1 | h1
  · exact (hr (h0.trans h1.symm)).elim
  · simpa [U, h0, h1, sub_ne_zero] using hcol
  · simpa [U, h0, h1, sub_ne_zero] using hcol.symm
  · exact (hr (h0.trans h1.symm)).elim

private lemma total_transpose {K : Type} [Field K] {a b : ℕ}
    {U : Matrix (Fin a) (Fin b) K} (h : Total U) : Total U.transpose := by
  intro k u v hu hv
  rw [← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.transpose_transpose]
  exact h k v u hv hu

private lemma visible_sum {K : Type} [Field K] [Fintype K] {m : ℕ} (hm : 0 < m) :
    (∃ D : Bool → Matrix (Pos 2 m) (Pos 2 m) K, ∀ x : Pos 2 m → Bool,
      (selected D x).det ≠ 0 ↔ (ones x).card = 2) ↔ m ≤ Fintype.card K - 1 := by
  classical
  constructor
  · rintro ⟨D, hD⟩
    have hbase : (ones (baseline : Pos 2 m → Bool)).card = 2 := by
      have h : changed (baseline : Pos 2 m → Bool) baseline = ∅ := by
        ext i
        simp [mem_changed]
      rw [ones_eq_two, h]
      simp [leftSet, rightSet]
    have hB := (hD baseline).mpr hbase
    let C : Matrix (Pos 2 m) (Pos 2 m) K :=
      selected D (fun i => !baseline i) * (selected D baseline)⁻¹
    have ht' (x : Pos 2 m → Bool) :
        (C.submatrix (fun i : ↥(changed baseline x) => i.val)
          (fun j : ↥(changed baseline x) => j.val)).det ≠ 0 ↔
        (leftSet (changed baseline x)).card = (rightSet (changed baseline x)).card := by
      have hx : (selected D x).det ≠ 0 ↔ (pinned baseline x C).det ≠ 0 :=
        selected_normalize D baseline hB x
      rw [← det_changed, ← hx, hD, ones_eq_two]
    have ht : Tested C := by
      intro S
      have hi := ht' (inputFor baseline S)
      rw [changed_inputFor] at hi
      exact (det_ne_inst _ _ _).trans hi
    have htU := (result (by decide : 0 < 2) hm C).mp ht
    exact total_card _ htU.2.2.1
  · intro h
    obtain ⟨U, hU⟩ := total_of_card (K := K) h
    let C : Matrix (Pos 2 m) (Pos 2 m) K := Matrix.fromBlocks 0 U U.transpose 0
    have ht : Tested C := tested_of_blocks C
      (fun _ _ => rfl) (fun _ _ => rfl) hU (total_transpose hU)
    refine ⟨fun b => pinned baseline (fun _ => b) C, ?_⟩
    intro x
    change (pinned baseline x C).det ≠ 0 ↔ (ones x).card = 2
    rw [det_changed, ones_eq_two]
    exact (det_ne_inst _ _ _).trans (ht _)

lemma visible {K : Type} [Field K] [Fintype K] {n : ℕ} (hn : 3 ≤ n) :
    (∃ D : Bool → Matrix (Fin n) (Fin n) K, ∀ x : Fin n → Bool,
      (selected D x).det ≠ 0 ↔ (ones x).card = 2) ↔ n ≤ Fintype.card K + 1 := by
  classical
  let m := n - 2
  have hm : 0 < m := by dsimp [m]; omega
  let e : Pos 2 m ≃ Fin n := finSumFinEquiv.trans (finCongr (by dsimp [m]; omega))
  have hTransfer :
      (∃ D : Bool → Matrix (Fin n) (Fin n) K, ∀ x : Fin n → Bool,
        (selected D x).det ≠ 0 ↔ (ones x).card = 2) ↔
      (∃ D : Bool → Matrix (Pos 2 m) (Pos 2 m) K, ∀ x : Pos 2 m → Bool,
        (selected D x).det ≠ 0 ↔ (ones x).card = 2) := by
    constructor
    · rintro ⟨D, hD⟩
      refine ⟨fun b => (D b).submatrix e e, fun x => ?_⟩
      have he : selected (fun b => (D b).submatrix e e) x =
          (selected D (x ∘ e.symm)).submatrix e e := by
        ext i j
        simp [selected, Matrix.submatrix_apply]
      have hc := ones_congr e (x ∘ e.symm)
      have hfun : (x ∘ e.symm) ∘ e = x := by funext i; simp
      rw [hfun] at hc
      rw [he, Matrix.det_submatrix_equiv_self, hD, ← hc]
    · rintro ⟨D, hD⟩
      refine ⟨fun b => (D b).submatrix e.symm e.symm, fun x => ?_⟩
      have he : selected (fun b => (D b).submatrix e.symm e.symm) x =
          (selected D (x ∘ e)).submatrix e.symm e.symm := by
        ext i j
        simp [selected, Matrix.submatrix_apply]
      rw [he, Matrix.det_submatrix_equiv_self, hD, ones_congr]
  rw [hTransfer, visible_sum hm]
  have hK : 0 < Fintype.card K := Fintype.card_pos
  dsimp [m]
  omega

private abbrev Arc (m : ℕ) := (Fin 2 × Fin m) ⊕ (Fin m × Fin 2)

private def tail {m : ℕ} : Arc m → Pos 2 m :=
  Sum.elim (fun a => Sum.inl a.1) (fun a => Sum.inr a.1)

private def head {m : ℕ} : Arc m → Pos 2 m :=
  Sum.elim (fun a => Sum.inr a.2) (fun a => Sum.inl a.2)

private def arcs {m : ℕ} : Matrix (Pos 2 m ⊕ Arc m) (Pos 2 m ⊕ Arc m) (ZMod 2) :=
  Matrix.fromBlocks 0 (fun i a => if i = tail a then 1 else 0)
    (fun a i => if head a = i then 1 else 0) 0

private def extension {m : ℕ} : Pos 2 m ⊕ Arc m → Bool :=
  Sum.elim baseline (fun _ => false)

private def liftSet {W A : Type*} (S : Finset W) (T : Finset A) :
    (↥S ⊕ ↥T) → W ⊕ A :=
  Sum.elim (fun i => Sum.inl i.val) (fun a => Sum.inr a.val)

private lemma active_arcs {m : ℕ} (x : Pos 2 m → Bool) (y : Arc m → Bool) :
    let S := changed baseline x
    let T := changed (fun _ => false) y
    (pinned extension (Sum.elim x y) arcs).det =
      (arcs.submatrix (liftSet S T) (liftSet S T)).det := by
  classical
  let S := changed baseline x
  let T := changed (fun _ => false) y
  let L : ↥S ≃ {i // x i ≠ baseline i} := Equiv.subtypeEquivRight (fun _ => mem_changed)
  let R : ↥T ≃ {i // y i ≠ false} := Equiv.subtypeEquivRight (fun _ => mem_changed)
  let e : (↥S ⊕ ↥T) ≃ {i // Sum.elim x y i ≠ extension i} :=
    (Equiv.sumCongr L R).trans
      (Equiv.subtypeSum (p := fun i : Pos 2 m ⊕ Arc m => Sum.elim x y i ≠ extension i)).symm
  rw [det_pinned_minor]
  let p : {i // Sum.elim x y i ≠ extension i} → Pos 2 m ⊕ Arc m := Subtype.val
  let M := arcs.submatrix p p
  have he (i : ↥S ⊕ ↥T) : (e i).val = liftSet S T i := by cases i <;> rfl
  have hM : M.submatrix e e = arcs.submatrix (liftSet S T) (liftSet S T) := by
    ext i j
    simp only [M, p, Matrix.submatrix_apply, he]
  exact (Matrix.det_submatrix_equiv_self e M).symm.trans (congrArg Matrix.det hM)

private lemma support_of_det {I K : Type*} [Fintype I] [DecidableEq I] [Field K]
    (C : Matrix I I K) (h : C.det ≠ 0) : ∃ σ : Equiv.Perm I, ∀ i, C (σ i) i ≠ 0 := by
  classical
  by_contra hn
  apply h
  rw [Matrix.det_apply]
  apply Finset.sum_eq_zero
  intro σ _
  have hz : ∃ i, C (σ i) i = 0 := by
    by_contra hall
    exact hn ⟨σ, fun i hi => hall ⟨i,hi⟩⟩
  obtain ⟨i, hi⟩ := hz
  rw [Finset.prod_eq_zero (f := fun j => C (σ j) j) (mem_univ i) hi, smul_zero]

private lemma balance_of_flip {m : ℕ} (S : Finset (Pos 2 m))
    (f : ↥S → ↥S) (hf : Function.Injective f)
    (flip : ∀ i, baseline (f i).val ≠ baseline i.val) :
    (leftSet S).card = (rightSet S).card := by
  classical
  let e := splitSet S
  have left (i : ↥(leftSet S)) : ∃ j : ↥(rightSet S), f (e (Sum.inl i)) = e (Sum.inr j) := by
    obtain ⟨k,hk⟩ := e.surjective (f (e (Sum.inl i)))
    cases k with
    | inl j =>
      have h := flip (e (Sum.inl i))
      rw [← hk] at h
      exact (h rfl).elim
    | inr j => exact ⟨j,hk.symm⟩
  have right (j : ↥(rightSet S)) : ∃ i : ↥(leftSet S), f (e (Sum.inr j)) = e (Sum.inl i) := by
    obtain ⟨k,hk⟩ := e.surjective (f (e (Sum.inr j)))
    cases k with
    | inl i => exact ⟨i,hk.symm⟩
    | inr i =>
      have h := flip (e (Sum.inr j))
      rw [← hk] at h
      exact (h rfl).elim
  have hi : Function.Injective (fun i => (left i).choose) := by
    intro i j h
    exact Sum.inl.inj (e.injective (hf
      ((left i).choose_spec.trans ((congrArg (fun a => e (Sum.inr a)) h).trans
        (left j).choose_spec.symm))))
  have hj : Function.Injective (fun i => (right i).choose) := by
    intro i j h
    exact Sum.inr.inj (e.injective (hf
      ((right i).choose_spec.trans ((congrArg (fun a => e (Sum.inl a)) h).trans
        (right j).choose_spec.symm))))
  simpa only [Fintype.card_coe] using le_antisymm
    (Fintype.card_le_of_injective _ hi) (Fintype.card_le_of_injective _ hj)

private lemma sound_arcs {m : ℕ} (S : Finset (Pos 2 m)) (T : Finset (Arc m))
    (h : (arcs.submatrix (liftSet S T) (liftSet S T)).det ≠ 0) :
    (leftSet S).card = (rightSet S).card := by
  classical
  let M := arcs.submatrix (liftSet S T) (liftSet S T)
  obtain ⟨σ, hσ⟩ := support_of_det M h
  have step (s : ↥S) : ∃ t : ↥S, σ (σ (Sum.inl s)) = Sum.inl t ∧
      baseline t.val ≠ baseline s.val := by
    cases hA : σ (Sum.inl s) with
    | inl a =>
      exact (hσ (Sum.inl s) (by rw [hA]; rfl)).elim
    | inr a =>
      have hHead : head a.val = s.val := by
        by_contra hn
        apply hσ (Sum.inl s)
        rw [hA]
        change (if head a.val = s.val then (1 : ZMod 2) else 0) = 0
        exact if_neg hn
      cases hB : σ (Sum.inr a) with
      | inr t =>
        exact (hσ (Sum.inr a) (by rw [hB]; rfl)).elim
      | inl t =>
        have hTail : t.val = tail a.val := by
          by_contra hn
          apply hσ (Sum.inr a)
          rw [hB]
          change (if t.val = tail a.val then (1 : ZMod 2) else 0) = 0
          exact if_neg hn
        refine ⟨t, rfl, ?_⟩
        rw [hTail, ← hHead]
        cases a.val <;> simp [baseline, tail, head]
  apply balance_of_flip S (fun s => (step s).choose)
  · intro s t hst
    apply Sum.inl.inj (σ.injective (σ.injective ?_))
    exact (step s).choose_spec.1.trans ((congrArg Sum.inl hst).trans
      (step t).choose_spec.1.symm)
  · intro s
    exact (step s).choose_spec.2

private lemma complete_arcs {m : ℕ} (S : Finset (Pos 2 m))
    (h : (leftSet S).card = (rightSet S).card) :
    ∃ y : Arc m → Bool,
      let T := changed (fun _ => false) y
      (arcs.submatrix (liftSet S T) (liftSet S T)).det ≠ 0 := by
  classical
  let e := splitSet S
  let q := Finset.equivOfCardEq h
  let f : Equiv.Perm ↥S := e.symm.trans
    ((Equiv.sumCongr q q.symm).trans ((Equiv.sumComm _ _).trans e))
  let edge (s : ↥S) : Arc m :=
    match e.symm s with
    | Sum.inl i => Sum.inl (i.val, (q i).val)
    | Sum.inr j => Sum.inr (j.val, (q.symm j).val)
  have hTail (s : ↥S) : tail (edge s) = s.val := by
    obtain ⟨i,rfl⟩ := e.surjective s
    simp only [edge, Equiv.symm_apply_apply]
    cases i <;> rfl
  have hHead (s : ↥S) : head (edge s) = (f s).val := by
    obtain ⟨i,rfl⟩ := e.surjective s
    simp only [edge, f, Equiv.trans_apply, Equiv.symm_apply_apply]
    cases i <;> rfl
  let y (a : Arc m) : Bool := decide (∃ s : ↥S, edge s = a)
  let T := changed (fun _ => false) y
  have hT (a : Arc m) : a ∈ T ↔ ∃ s : ↥S, edge s = a := by
    rw [mem_changed]
    change decide (∃ s : ↥S, edge s = a) ≠ false ↔ _
    simp only [Bool.not_eq_false, decide_eq_true_eq]
  let g : ↥S ≃ ↥T := Equiv.ofBijective
    (fun s => ⟨edge s,(hT _).mpr ⟨s,rfl⟩⟩) (by
      constructor
      · intro s t hst
        apply Subtype.ext
        exact (hTail s).symm.trans ((congrArg (fun a : ↥T => tail a.val) hst).trans (hTail t))
      · intro a
        obtain ⟨s,hs⟩ := (hT a.val).mp a.property
        exact ⟨s, Subtype.ext hs⟩)
  let l (s : ↥S) : Pos 2 m ⊕ Arc m := Sum.inl s.val
  let r (s : ↥S) : Pos 2 m ⊕ Arc m := Sum.inr (edge s)
  let M := arcs.submatrix (liftSet S T) (liftSet S T)
  let G : (↥S ⊕ ↥S) ≃ (↥S ⊕ ↥T) := Equiv.sumCongr (Equiv.refl _) g
  have hMat : M.submatrix G G = arcs.submatrix (Sum.elim l r) (Sum.elim l r) := by
    ext i j
    cases i <;> cases j <;> rfl
  have hU : arcs.submatrix l r = 1 := by
    ext i j
    change (if i.val = tail (edge j) then (1 : ZMod 2) else 0) = (1 : Matrix ↥S ↥S _) i j
    rw [hTail, Matrix.one_apply]
    by_cases hij : i = j
    · subst j
      simp only [if_pos rfl]
    · exact (if_neg (fun hz => hij (Subtype.ext hz))).trans (if_neg hij).symm
  let B := arcs.submatrix r l
  have hB : B.submatrix f.symm id = 1 := by
    ext i j
    change (if head (edge (f.symm i)) = j.val then (1 : ZMod 2) else 0) = (1 : Matrix ↥S ↥S _) i j
    rw [hHead, f.apply_symm_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst j
      simp only [if_pos rfl]
    · exact (if_neg (fun hz => hij (Subtype.ext hz))).trans (if_neg hij).symm
  have hBdet : B.det ≠ 0 := by
    intro hz
    have hp := Matrix.det_permute f.symm B
    rw [hB, Matrix.det_one, hz, mul_zero] at hp
    exact one_ne_zero hp
  have he := Matrix.det_submatrix_equiv_self G M
  rw [hMat] at he
  refine ⟨y, ?_⟩
  change M.det ≠ 0
  rw [← he, cross_det arcs l r (fun _ _ => rfl) (fun _ _ => rfl), hU, Matrix.det_one]
  exact ⟨one_ne_zero, hBdet⟩

private lemma hidden_sum (m : ℕ) :
    ∃ A : Bool → Matrix (Pos 2 m ⊕ Arc m) (Pos 2 m ⊕ Arc m) (ZMod 2),
    ∀ x : Pos 2 m → Bool, (∃ y : Arc m → Bool,
      (selected A (Sum.elim x y)).det ≠ 0) ↔ (ones x).card = 2 := by
  classical
  refine ⟨fun b => pinned extension (fun _ => b) arcs, fun x => ?_⟩
  rw [ones_eq_two]
  constructor
  · rintro ⟨y,hy⟩
    change (pinned extension (Sum.elim x y) arcs).det ≠ 0 at hy
    rw [active_arcs x y] at hy
    exact sound_arcs _ _ hy
  · intro h
    obtain ⟨y,hy⟩ := complete_arcs _ h
    refine ⟨y, ?_⟩
    change (pinned extension (Sum.elim x y) arcs).det ≠ 0
    rw [active_arcs x y]
    exact hy

lemma hidden {n : ℕ} (hn : 3 ≤ n) :
    ∃ A : Bool → Matrix (Fin n ⊕ Fin (4*(n-2))) (Fin n ⊕ Fin (4*(n-2))) (ZMod 2),
    ∀ x : Fin n → Bool, (∃ y : Fin (4*(n-2)) → Bool,
      (selected A (Sum.elim x y)).det ≠ 0) ↔ (ones x).card = 2 := by
  classical
  let m := n - 2
  let e : Pos 2 m ≃ Fin n := finSumFinEquiv.trans (finCongr (by dsimp [m]; omega))
  let f : Arc m ≃ Fin (4*m) := Fintype.equivFinOfCardEq (by
    simp only [Arc, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega)
  let E := Equiv.sumCongr e f
  obtain ⟨A,hA⟩ := hidden_sum m
  refine ⟨fun b => (A b).submatrix E.symm E.symm, fun x => ?_⟩
  have he (y : Fin (4*m) → Bool) :
      selected (fun b => (A b).submatrix E.symm E.symm) (Sum.elim x y) =
      (selected A (Sum.elim (x ∘ e) (y ∘ f))).submatrix E.symm E.symm := by
    ext i j
    have hi : Sum.elim x y i = Sum.elim (x ∘ e) (y ∘ f) (E.symm i) := by
      cases i with
      | inl i =>
        change x i = x (e (e.symm i))
        rw [e.apply_symm_apply]
      | inr i =>
        change y i = y (f (f.symm i))
        rw [f.apply_symm_apply]
    change A (Sum.elim x y i) (E.symm i) (E.symm j) =
      A (Sum.elim (x ∘ e) (y ∘ f) (E.symm i)) (E.symm i) (E.symm j)
    rw [hi]
  rw [← ones_congr e x, ← hA (x ∘ e)]
  constructor
  · rintro ⟨y,hy⟩
    use y ∘ f
    rwa [he y, Matrix.det_submatrix_equiv_self] at hy
  · rintro ⟨y,hy⟩
    use y ∘ f.symm
    rw [he (y ∘ f.symm), Matrix.det_submatrix_equiv_self]
    have hc : (y ∘ f.symm) ∘ f = y := by funext a; simp
    rwa [hc]

end PEqualNP.Outside.L_lib_2664_aux

theorem PEqualNP.Outside.L_lib_2664 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (K : Type) [Field K] [Fintype K] (n : Nat), 3 ≤ n →
  let V := Sum (Fin n) (Fin (4*(n-2)))
  let two := fun (x : Fin n → Bool) =>
    (Finset.univ.filter (fun i => x i = true)).card = 2
  (∃ A : Bool → Matrix V V (ZMod 2), ∀ x : Fin n → Bool,
    (∃ y : Fin (4*(n-2)) → Bool,
      Matrix.det (fun i j : V => A (Sum.elim x y i) i j) ≠ 0) ↔ two x) ∧
  ((∃ D : Bool → Matrix (Fin n) (Fin n) K, ∀ x : Fin n → Bool,
    Matrix.det (fun i j : Fin n => D (x i) i j) ≠ 0 ↔ two x) ↔
    n ≤ Fintype.card K + 1)) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro K _ _ n hn
  constructor
  · obtain ⟨A,hA⟩ := PEqualNP.Outside.L_lib_2664_aux.hidden hn
    refine ⟨A, fun x => Iff.trans ?_ (hA x)⟩
    apply exists_congr
    intro y
    exact PEqualNP.Outside.L_lib_2664_aux.det_ne_inst _ _ _
  · refine Iff.trans ?_ (PEqualNP.Outside.L_lib_2664_aux.visible hn)
    apply exists_congr
    intro D
    apply forall_congr'
    intro x
    exact iff_congr (PEqualNP.Outside.L_lib_2664_aux.det_ne_inst _ _ _) Iff.rfl

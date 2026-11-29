import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2007

open Polynomial

abbrev Mat := Fin 4 × Fin 5 → ℂ
abbrev Matching := Fin 4 ↪ Fin 5

noncomputable def affine (a b : ℂ) : Polynomial ℂ := C a + C b * X

noncomputable def permanent (Z : Mat) : ℂ := ∑ f : Matching, ∏ r : Fin 4, Z (r,f r)

lemma affine_eval (a b x : ℂ) : (affine a b).eval x = a + b*x := by simp [affine]

lemma affine_derivative (a b : ℂ) : (affine a b).derivative = C b := by
  simp [affine, derivative_mul]

lemma affine_degree (a b : ℂ) : (affine a b).natDegree ≤ 1 := by
  apply natDegree_add_le_of_degree_le
  · simp
  · exact natDegree_mul_le_of_le (m := 0) (n := 1) (by simp) (by simp)

lemma affine_coeff (a b : ℂ) : (affine a b).coeff 1 = b := by
  simp [affine]

lemma constant_of_eval (P : Polynomial ℂ) (c : ℂ) (h : ∀ x, P.eval x = c) : P = C c := by
  apply eq_of_infinite_eval_eq
  convert Set.infinite_univ (α := ℂ) using 1
  ext x; simp [h]

lemma permanent_zero (Z : Mat)
    (h : ∀ x : ℂ, (∑ f : Matching, ∏ r : Fin 4, (1 + x*Z (r,f r))) = 120) :
    permanent Z = 0 := by
  let P : Polynomial ℂ := ∑ f : Matching, ∏ r : Fin 4, affine 1 (Z (r,f r))
  have hP : P = C (120 : ℂ) := by
    apply constant_of_eval
    intro x
    simpa only [P, eval_finsetSum, eval_prod, affine_eval, mul_comm] using h x
  have hcoef : P.coeff 4 = permanent Z := by
    simp only [P, finsetSum_coeff, permanent]
    apply Finset.sum_congr rfl
    intro f hf
    have hh := coeff_prod_of_natDegree_le (s := (Finset.univ : Finset (Fin 4)))
      (fun r => affine 1 (Z (r,f r))) 1 (fun r _ => affine_degree _ _)
    simpa only [Finset.card_univ, Fintype.card_fin, Nat.mul_one, affine_coeff] using hh
  rw [hP] at hcoef
  simpa [coeff_C] using hcoef.symm

noncomputable def dEntry (i : Fin 4) (U Z : Mat) (j : Fin 5) : ℂ :=
  ((Finset.univ : Finset Matching).filter (fun f => f i = j)).sum
    (fun f => (Finset.univ.erase i).sum (fun h =>
      Z (h, f h) * (((Finset.univ.erase i).erase h).prod (fun r => U (r,f r)))))

lemma cofactor_identity (i : Fin 4) (U Z : Mat) (hrow : ∀ j, U (i,j) = 0)
    (h : ∀ x : ℂ, permanent (fun r => U r + x*Z r) = 0) :
    (∑ j : Fin 5, Z (i,j) * dEntry i U Z j) = 0 := by
  let P : Polynomial ℂ := ∑ f : Matching, ∏ r : Fin 4, affine (U (r,f r)) (Z (r,f r))
  let Q : Polynomial ℂ := ∑ f : Matching, C (Z (i,f i)) *
    ∏ r ∈ (Finset.univ : Finset (Fin 4)).erase i, affine (U (r,f r)) (Z (r,f r))
  have hP : P = 0 := by
    have hh : P = C 0 := constant_of_eval P 0 (fun x => by
      simpa only [P, permanent, eval_finsetSum, eval_prod, affine_eval, mul_comm] using h x)
    simpa using hh
  have hfact : P = X*Q := by
    simp only [P, Q, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro f hf
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [affine, hrow, map_zero, zero_add]
    ac_rfl
  have hQ : Q = 0 := by
    rw [hP] at hfact
    exact (mul_eq_zero.mp hfact.symm).resolve_left X_ne_zero
  have hd := congrArg (fun P : Polynomial ℂ => P.derivative.eval 0) hQ
  have hs : (∑ f : Matching, Z (i,f i) * (∑ h ∈ Finset.univ.erase i,
      Z (h,f h) * ∏ r ∈ (Finset.univ.erase i).erase h, U (r,f r))) = 0 := by
    simpa only [Q, derivative_sum, derivative_mul, derivative_C, zero_mul, zero_add,
      derivative_prod_finset, affine_derivative, eval_finsetSum, eval_mul, eval_prod, eval_C,
      affine_eval, mul_zero, add_zero, derivative_zero, eval_zero, mul_comm] using hd
  let q (f : Matching) : ℂ := ∑ h ∈ Finset.univ.erase i,
    Z (h, f h) * ∏ r ∈ (Finset.univ.erase i).erase h, U (r, f r)
  change (∑ j : Fin 5, Z (i,j) * ∑ f : Matching with f i = j, q f) = 0
  calc
    _ = ∑ j : Fin 5, ∑ f : Matching with f i = j, Z (i,f i) * q f := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro f hf
      rw [(Finset.mem_filter.mp hf).2]
    _ = ∑ f : Matching, Z (i,f i) * q f :=
      Finset.sum_fiberwise_of_maps_to (g := fun f : Matching => f i)
        (fun _ _ => Finset.mem_univ _) _
    _ = 0 := hs

def dot (x y : Fin 4 → ℂ) : ℂ := ∑ j, x j * y j

lemma dot_add_left (x y z : Fin 4 → ℂ) : dot (x+y) z = dot x z + dot y z := by
  simp [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma dot_add_right (x y z : Fin 4 → ℂ) : dot x (y+z) = dot x y + dot x z := by
  simp [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma dot_single (j : Fin 4) (x : Fin 4 → ℂ) : dot (Pi.single j (1 : ℂ)) x = x j := by
  classical
  simp [dot, Pi.single_apply, ite_mul, Finset.sum_ite_eq']

lemma descend {M : Type} [AddCommGroup M] [Module ℂ M] (T B : M →ₗ[ℂ] (Fin 4 → ℂ))
    (hT : Function.Surjective T) (hd : ∀ z, dot (T z) (B z) = 0) :
    ∃! A : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ),
      (∀ x y, dot x (A y) + dot y (A x) = 0) ∧ ∀ z, A (T z) = B z := by
  classical
  have hp (z w : M) : dot (T z) (B w) + dot (T w) (B z) = 0 := by
    have h := hd (z+w)
    simpa only [map_add, dot_add_left, dot_add_right, hd, zero_add, add_zero, add_comm] using h
  have hz (w : M) (hw : T w = 0) : B w = 0 := by
    ext j
    obtain ⟨z,hz⟩ := hT (Pi.single j (1 : ℂ))
    have h := hp z w
    rw [hw,hz,dot_single] at h
    simpa [dot] using h
  let e (j : Fin 4) : M := Classical.choose (hT (Pi.single j (1 : ℂ)))
  have he (j : Fin 4) : T (e j) = Pi.single j (1 : ℂ) := Classical.choose_spec (hT (Pi.single j 1))
  let R : (Fin 4 → ℂ) →ₗ[ℂ] M :=
    { toFun := fun x => ∑ j, x j • e j
      map_add' := by
        intro x y
        simp [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro a x
        simp [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum] }
  have hR (x : Fin 4 → ℂ) : T (R x) = x := by
    ext j
    change T (∑ k, x k • e k) j = x j
    simp [map_sum, he, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      mul_ite]
  let A := B.comp R
  have hA (z : M) : A (T z) = B z := by
    have h := hz (R (T z)-z) (by rw [map_sub,hR,sub_self])
    rw [map_sub,sub_eq_zero] at h
    exact h
  refine ⟨A,⟨?_,hA⟩,?_⟩
  · intro x y
    obtain ⟨z,rfl⟩ := hT x
    obtain ⟨w,rfl⟩ := hT y
    simpa only [hA] using hp z w
  · intro A' hA'
    apply LinearMap.ext
    intro x
    obtain ⟨z,rfl⟩ := hT x
    rw [hA'.2,hA]

lemma dEntry_add (i : Fin 4) (U Z W : Mat) (j : Fin 5) :
    dEntry i U (Z+W) j = dEntry i U Z j + dEntry i U W j := by
  simp [dEntry, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma dEntry_smul (i : Fin 4) (U Z : Mat) (a : ℂ) (j : Fin 5) :
    dEntry i U (a • Z) j = a * dEntry i U Z j := by
  simp only [dEntry, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

noncomputable def difference (L : Submodule ℂ Mat) (i : Fin 4) (U : Mat) : L →ₗ[ℂ] (Fin 4 → ℂ) where
  toFun Z j := dEntry i U Z.val j.castSucc - dEntry i U Z.val (Fin.last 4)
  map_add' Z W := by
    ext j
    change dEntry i U (Z.val+W.val) j.castSucc - dEntry i U (Z.val+W.val) (Fin.last 4) = _
    simp only [dEntry_add, Pi.add_apply]
    ring
  map_smul' a Z := by
    ext j
    change dEntry i U (a • Z.val) j.castSucc - dEntry i U (a • Z.val) (Fin.last 4) = _
    simp only [dEntry_smul, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    ring

end PEqualNP.Outside.L_lib_2007

open PEqualNP.Outside.L_lib_2007 in
theorem PEqualNP.Outside.L_lib_2007 : (∀ (L : Submodule ℂ (Fin 4 × Fin 5 → ℂ)),
  (∀ Z ∈ L, (∀ r, (∑ j, Z (r,j)) = 0) ∧ (∀ j, (∑ r, Z (r,j)) = 0) ∧
    (∑ f : Fin 4 ↪ Fin 5, ∏ r : Fin 4, (1 + Z (r,f r))) = 120) →
  ∀ i : Fin 4,
    let T : L →ₗ[ℂ] (Fin 4 → ℂ) :=
      { toFun := fun Z j => Z.val (i, j.castSucc)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    Function.Surjective T → ∀ X : LinearMap.ker T,
      let dC := fun (Z : L) (j : Fin 5) =>
        ((Finset.univ : Finset (Fin 4 ↪ Fin 5)).filter (fun f => f i = j)).sum
          (fun f => (Finset.univ.erase i).sum (fun h =>
            Z.val (h, f h) * (((Finset.univ.erase i).erase h).prod
              (fun r => X.val.val (r, f r)))))
      ∃! A : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ),
        (∀ x y, (∑ j, x j * A y j) + (∑ j, y j * A x j) = 0) ∧
        ∀ Z : L, ∀ j : Fin 4, A (T Z) j = dC Z j.castSucc - dC Z (Fin.last 4)) := by
  intro L hL i T hT X dC
  have hP (Z : L) : permanent Z.val = 0 := by
    apply permanent_zero
    intro x
    exact (hL (x • Z).val (x • Z).property).2.2
  have hLast (Z : L) : Z.val (i,Fin.last 4) = -(∑ j : Fin 4, T Z j) := by
    have h := (hL Z.val Z.property).1 i
    rw [Fin.sum_univ_castSucc] at h
    change (∑ j : Fin 4, T Z j) + Z.val (i,Fin.last 4) = 0 at h
    linear_combination h
  have hX : T X.val = 0 := LinearMap.mem_ker.mp X.property
  have hRow (j : Fin 5) : X.val.val (i,j) = 0 := by
    refine Fin.lastCases ?_ (fun k => ?_) j
    · rw [hLast X.val, hX]
      simp
    · exact congrFun hX k
  let B := difference L i X.val.val
  have hD (Z : L) : dot (T Z) (B Z) = 0 := by
    have h := cofactor_identity i X.val.val Z.val hRow (fun s => hP (X.val+s • Z))
    rw [Fin.sum_univ_castSucc, hLast Z, neg_mul, Finset.sum_mul] at h
    change (∑ j : Fin 4, T Z j * (dEntry i X.val.val Z.val j.castSucc -
      dEntry i X.val.val Z.val (Fin.last 4))) = 0
    simp only [mul_sub, Finset.sum_sub_distrib]
    linear_combination h
  obtain ⟨A,hA,hUnique⟩ := descend T B hT hD
  refine ⟨A, ⟨hA.1, fun Z j => congrFun (hA.2 Z) j⟩, ?_⟩
  intro A' hA'
  exact hUnique A' ⟨hA'.1, fun Z => funext (hA'.2 Z)⟩

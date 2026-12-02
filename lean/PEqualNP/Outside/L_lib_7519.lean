import PEqualNP.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace PEqualNP.Outside.L_lib_7519_aux

variable {K : Type} [Field K]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def block (A B C : Matrix ι ι K) : Matrix (ZMod 3 × ι) (ZMod 3 × ι) K :=
  fun x y => if y.1 = x.1 then A x.2 y.2
    else if y.1 = x.1 + 1 then B x.2 y.2 else C x.2 y.2

def sheet (v : ZMod 3 × ι → K) (i : ZMod 3) : ι → K := fun u => v (i, u)

lemma three_cases (i : ZMod 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  revert i
  decide

lemma sum_three (f : ZMod 3 → K) : ∑ i, f i = f 0 + f 1 + f 2 := by
  have hu : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  rw [hu]
  rw [Finset.sum_insert (by decide : (0 : ZMod 3) ∉ ({1, 2} : Finset (ZMod 3))),
    Finset.sum_insert (by decide : (1 : ZMod 3) ∉ ({2} : Finset (ZMod 3))),
    Finset.sum_singleton]
  ring

lemma block_mulVec (A B C : Matrix ι ι K) (v : ZMod 3 × ι → K) (i : ZMod 3) (u : ι) :
    (block A B C).mulVec v (i, u) =
      A.mulVec (sheet v i) u + B.mulVec (sheet v (i + 1)) u + C.mulVec (sheet v (i + 2)) u := by
  have h01 : (0 : ZMod 3) ≠ 1 := by decide
  have h02 : (0 : ZMod 3) ≠ 2 := by decide
  have h12 : (1 : ZMod 3) ≠ 2 := by decide
  have h11 : (1 : ZMod 3) + 1 = 2 := by decide
  have h12a : (1 : ZMod 3) + 2 = 0 := by decide
  have h21 : (2 : ZMod 3) + 1 = 0 := by decide
  have h22 : (2 : ZMod 3) + 2 = 1 := by decide
  rcases three_cases i with rfl | rfl | rfl <;>
    simp only [block, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, sum_three, sheet] <;>
    simp only [zero_add, h11, h12a, h21, h22, h01, Ne.symm h01, h02, Ne.symm h02,
      h12, Ne.symm h12, eq_self_iff_true, ite_true, ite_false] <;> ring

end PEqualNP.Outside.L_lib_7519_aux

open PEqualNP.Outside.L_lib_7519_aux in
theorem PEqualNP.Outside.L_lib_7519 : ∀ (K : Type) [Field K] [CharP K 3] (ι : Type) [Fintype ι] [DecidableEq ι]
    (A B C : Matrix ι ι K),
  A + B + C = 0 → (B - C).det ≠ 0 →
  let M : Matrix (ZMod 3 × ι) (ZMod 3 × ι) K := fun x y =>
    if y.1 = x.1 then A x.2 y.2
    else if y.1 = x.1 + 1 then B x.2 y.2
    else C x.2 y.2
  ∀ v : ZMod 3 × ι → K,
    M.mulVec v = 0 ↔ ∀ (i j : ZMod 3) (u : ι), v (i, u) = v (j, u) := by
  intro K hK hchar ι hι hdec A B C hsum hdet
  change ∀ v, (block A B C).mulVec v = 0 ↔
    ∀ (i j : ZMod 3) (u : ι), v (i, u) = v (j, u)
  have hu : IsUnit (B - C) :=
    (Matrix.isUnit_iff_isUnit_det (B - C)).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hinj : Function.Injective (B - C).mulVec :=
    Matrix.mulVec_injective_of_isUnit hu
  have h3 : (3 : K) = 0 := CharP.cast_eq_zero K 3
  have hsumv (w : ι → K) : A.mulVec w + B.mulVec w + C.mulVec w = 0 := by
    have ht := congrArg (fun D : Matrix ι ι K => D.mulVec w) hsum
    simpa [Matrix.add_mulVec] using ht
  intro v
  let v0 : ι → K := sheet v 0
  let v1 : ι → K := sheet v 1
  let v2 : ι → K := sheet v 2
  constructor
  · intro hv
    have h0 (u : ι) : A.mulVec v0 u + B.mulVec v1 u + C.mulVec v2 u = 0 := by
      have ht := (block_mulVec A B C v 0 u).symm.trans (congrFun hv (0, u))
      simpa [v0, v1, v2] using ht
    have h1 (u : ι) : A.mulVec v1 u + B.mulVec v2 u + C.mulVec v0 u = 0 := by
      have ht := (block_mulVec A B C v 1 u).symm.trans (congrFun hv (1, u))
      norm_num [v0, v1, v2] at ht ⊢
      exact ht
    have hDS : (B - C).mulVec (v0 + v1 + v2) = 0 := by
      ext u
      simp only [Matrix.sub_mulVec, Matrix.mulVec_add, Pi.sub_apply, Pi.add_apply, Pi.zero_apply]
      have hh0 := h0 u
      have hh1 := h1 u
      have hs0 := congrFun (hsumv v0) u
      have hs1 := congrFun (hsumv v1) u
      simp only [Pi.add_apply, Pi.zero_apply] at hs0 hs1
      linear_combination hh1 - hh0 + hs0 - hs1 - (C.mulVec v0 u) * h3 + (B.mulVec v1 u) * h3
    have hS : v0 + v1 + v2 = 0 := hinj (by simpa using hDS)
    have hD10 : (B - C).mulVec (v1 - v0) = 0 := by
      ext u
      simp only [Matrix.sub_mulVec, Matrix.mulVec_sub, Pi.sub_apply, Pi.zero_apply]
      have hh0 := h0 u
      have hs0 := congrFun (hsumv v0) u
      have hsC := congrFun (congrArg (fun w : ι → K => C.mulVec w) hS) u
      simp only [Matrix.mulVec_add, Pi.add_apply, Pi.zero_apply, Matrix.mulVec_zero] at hsC
      simp only [Pi.add_apply, Pi.zero_apply] at hs0
      linear_combination hh0 - hs0 - hsC + (C.mulVec v0 u) * h3
    have h10 : v1 = v0 := sub_eq_zero.mp (hinj (by simpa using hD10))
    have h20 : v2 = v0 := by
      ext u
      have hs := congrFun hS u
      have ht := congrFun h10 u
      simp only [Pi.add_apply, Pi.zero_apply] at hs
      linear_combination hs - ht - (v0 u) * h3
    have hall (i : ZMod 3) : sheet v i = v0 := by
      rcases three_cases i with rfl | rfl | rfl
      · rfl
      · exact h10
      · exact h20
    intro i j u
    exact congrFun ((hall i).trans (hall j).symm) u
  · intro hc
    have hall (i : ZMod 3) : sheet v i = v0 := by
      funext u
      exact hc i 0 u
    ext x
    rcases x with ⟨i, u⟩
    rw [block_mulVec]
    simp only [hall]
    simpa using congrFun (hsumv v0) u

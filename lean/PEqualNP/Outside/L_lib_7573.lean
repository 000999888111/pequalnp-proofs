import Mathlib

namespace PEqualNP.Outside.L_lib_7573_aux

private def localMatrix (K : Type) [Field K] (a b u v : Fin 3) : Matrix Bool Bool K :=
  Matrix.of fun p q => if (if p then u else a) ≠ (if q then v else b) then 1 else 0

private lemma overlap : ∀ a b u v : Fin 3,
    a ≠ b → u ≠ a → v ≠ b → u = v ∨ a = v ∨ u = b := by decide

private lemma local_det_ne_zero (K : Type) [Field K] (a b u v : Fin 3)
    (hab : a ≠ b) (hua : u ≠ a) (hvb : v ≠ b) : (localMatrix K a b u v).det ≠ 0 := by
  rw [← Matrix.det_submatrix_equiv_self finTwoEquiv, Matrix.det_fin_two]
  change localMatrix K a b u v false false * localMatrix K a b u v true true -
    localMatrix K a b u v false true * localMatrix K a b u v true false ≠ 0
  by_cases huv : u = v
  · have hav : a ≠ v := by simpa only [← huv] using hua.symm
    simp [localMatrix, hab, huv, hav, hvb]
  · rcases (overlap a b u v hab hua hvb).resolve_left huv with hav | hub
    · simp [localMatrix, huv, hav, hvb]
    · simp [localMatrix, hab, hub, hvb.symm]

private def tensor {K : Type} [Field K] {s : ℕ} (A : Fin s → Matrix Bool Bool K) :
    Matrix (Fin s → Bool) (Fin s → Bool) K :=
  Matrix.of fun x y => ∏ i, A i (x i) (y i)

private lemma tensor_mul {K : Type} [Field K] {s : ℕ}
    (A B : Fin s → Matrix Bool Bool K) :
    tensor A * tensor B = tensor (fun i => A i * B i) := by
  ext x z
  simp only [Matrix.mul_apply, tensor, Matrix.of_apply]
  simp_rw [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i (p : Bool) => A i (x i) p * B i p (z i))).symm

private lemma tensor_one (K : Type) [Field K] (s : ℕ) :
    tensor (fun _ : Fin s => (1 : Matrix Bool Bool K)) = 1 := by
  ext x y
  simp only [tensor, Matrix.of_apply, Matrix.one_apply]
  rw [Fintype.prod_boole]
  simp only [funext_iff]
  split <;> simp_all

private lemma tensor_full_rank {K : Type} [Field K] {s : ℕ}
    (A : Fin s → Matrix Bool Bool K) (hA : ∀ i, (A i).det ≠ 0) :
    (tensor A).rank = 2 ^ s := by
  let B : Fin s → Matrix Bool Bool K := fun i => (A i)⁻¹
  have hlocal : (fun i => A i * B i) = fun _ => 1 := by
    funext i
    exact Matrix.mul_nonsing_inv (A i) (isUnit_iff_ne_zero.mpr (hA i))
  have hmul : tensor A * tensor B = 1 := by
    rw [tensor_mul, hlocal, tensor_one]
  have hlo := Matrix.rank_mul_le_left (tensor A) (tensor B)
  rw [hmul, Matrix.rank_one] at hlo
  simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
    le_antisymm (Matrix.rank_le_card_width (tensor A)) hlo

end PEqualNP.Outside.L_lib_7573_aux

open PEqualNP.Outside.L_lib_7573_aux

theorem PEqualNP.Outside.L_lib_7573 :
    ∀ {K : Type} [Field K] (s : ℕ) (a b u1 v1 : Fin s → Fin 3),
      (∀ i : Fin s, a i ≠ b i) →
      (∀ i : Fin s, u1 i ≠ a i) →
      (∀ i : Fin s, v1 i ≠ b i) →
      (Matrix.of fun (x y : Fin s → Bool) =>
        if ∀ i : Fin s, (if x i then u1 i else a i) ≠ (if y i then v1 i else b i) then (1 : K) else 0).rank = 2 ^ s := by
  intro K _ s a b u1 v1 hab hua hvb
  let A : Fin s → Matrix Bool Bool K := fun i => localMatrix K (a i) (b i) (u1 i) (v1 i)
  calc
    _ = (tensor A).rank := by
      congr 1
      ext x y
      simp only [tensor, Matrix.of_apply, A, localMatrix]
      rw [Fintype.prod_boole]
      split <;> simp_all
    _ = 2 ^ s := tensor_full_rank A
      (fun i => local_det_ne_zero K (a i) (b i) (u1 i) (v1 i) (hab i) (hua i) (hvb i))

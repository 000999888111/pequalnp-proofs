import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7341_aux

theorem rk_add {F : Type} [Field F] {p q : ℕ} (A B : Matrix (Fin p) (Fin q) F) :
    (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  have e : (A + B).mulVecLin = A.mulVecLin + B.mulVecLin := by
    ext v i
    simp [Matrix.add_mulVec]
  rw [e]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

end PEqualNP.Outside.L_lib_7341_aux

open PEqualNP.Outside.L_lib_7341_aux in
theorem PEqualNP.Outside.L_lib_7341 : (∀ {F : Type} [Field F] (n p q : ℕ) (S : Finset (Fin n)) (A : Fin p → Fin n → F) (B : Fin q → Fin n → F) (R : (Fin n → F) → F) (Q : Fin n → (Fin n → F) → F), (∀ (r : Fin p) (i : Fin n), i ∈ S → A r i * A r i - A r i = 0) → (∀ x : Fin n → F, R x = Finset.univ.sum (fun i : Fin n => Q i x * (x i * x i - x i))) → let mix : (Fin n → F) → (Fin n → F) → Fin n → F := fun a b i => if i ∈ S then a i else b i; let MR : Matrix (Fin p) (Fin q) F := Matrix.of (fun r c => R (mix (A r) (B c))); let MQ : Fin n → Matrix (Fin p) (Fin q) F := fun k => Matrix.of (fun r c => Q k (mix (A r) (B c))); let T : Finset (Fin n) := Finset.univ.filter (fun k : Fin n => k ∉ S); Matrix.rank MR ≤ T.sum (fun k => Matrix.rank (MQ k)) ∧ (0 < Matrix.rank MR → ∃ k : Fin n, k ∉ S ∧ Matrix.rank MR ≤ T.card * Matrix.rank (MQ k))) := by
  intro F _ n p q S A B R Q hA hR mix MR MQ T

  let d : Fin n → Fin q → F := fun k c => B c k * B c k - B c k
  have hMR : MR = T.sum (fun k => MQ k * Matrix.diagonal (d k)) := by
    ext r c
    simp only [MR, MQ, Matrix.of_apply, Matrix.sum_apply, Matrix.mul_diagonal]
    rw [hR]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n => k ∉ S)]
    have h0 : (Finset.univ.filter (fun k : Fin n => ¬ k ∉ S)).sum
        (fun i => Q i (mix (A r) (B c)) * (mix (A r) (B c) i * mix (A r) (B c) i - mix (A r) (B c) i)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hiS : i ∈ S := by simpa using (Finset.mem_filter.mp hi).2
      have e : mix (A r) (B c) i = A r i := by simp [mix, hiS]
      rw [e, hA r i hiS, mul_zero]
    rw [h0, add_zero]
    apply Finset.sum_congr rfl
    intro i hi
    have hiS : i ∉ S := (Finset.mem_filter.mp hi).2
    have e : mix (A r) (B c) i = B c i := by simp [mix, hiS]
    rw [e]
  have hsum : ∀ (U : Finset (Fin n)), (U.sum (fun k => MQ k * Matrix.diagonal (d k))).rank ≤
      U.sum (fun k => (MQ k).rank) := by
    intro U
    induction U using Finset.induction_on with
    | empty => simp
    | insert a U ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (rk_add _ _).trans (Nat.add_le_add (Matrix.rank_mul_le_left _ _) ih)
  have h1 : MR.rank ≤ T.sum (fun k => (MQ k).rank) := by
    rw [hMR]; exact hsum T
  refine ⟨h1, ?_⟩
  intro hpos
  have hT : T.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.sum_empty] at h1
    omega
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image T (fun k => (MQ k).rank) hT
  refine ⟨k, (Finset.mem_filter.mp hk).2, ?_⟩
  calc MR.rank ≤ T.sum (fun k => (MQ k).rank) := h1
    _ ≤ T.sum (fun _ => (MQ k).rank) := Finset.sum_le_sum (fun j hj => hmax j hj)
    _ = T.card * (MQ k).rank := by rw [Finset.sum_const, smul_eq_mul]

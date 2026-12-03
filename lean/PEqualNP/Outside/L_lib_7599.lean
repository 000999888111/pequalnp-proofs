import Mathlib

namespace PEqualNP.Outside.L_lib_7599

open scoped BigOperators

private def localEntry {K : Type} [Field K] (a b : Fin 4) : K :=
  if a.val + b.val = 3 ∨ (a.val = 3 ∧ b.val = 3) then 1 else 0

private def inverseEntry {K : Type} [Field K] (a b : Fin 4) : K :=
  if a.val = 0 ∧ b.val = 0 then -1 else if a.val + b.val = 3 then 1 else 0

private lemma local_inverse {K : Type} [Field K] (a c : Fin 4) :
    ∑ b : Fin 4, (localEntry a b : K) * inverseEntry b c = if a = c then 1 else 0 := by
  fin_cases a <;> fin_cases c <;>
    norm_num [Fin.sum_univ_succ, localEntry, inverseEntry, Fin.isValue]

private lemma tensor_indicator {K : Type} [Field K] {r : ℕ} (x y : Fin r → Fin 4) :
    (∏ k, (localEntry (x k) (y k) : K)) =
      if ∀ k : Fin r, (x k).val + (y k).val = 3 ∨ ((x k).val = 3 ∧ (y k).val = 3)
      then 1 else 0 := by
  classical
  split_ifs with h
  · exact Finset.prod_eq_one (fun k _ => ite_eq_left (h k))
  · obtain ⟨k, hk⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right hk)

private lemma tensor_inverse {K : Type} [Field K] (r : ℕ) :
    (Matrix.of (fun x y : Fin r → Fin 4 => ∏ k, (localEntry (x k) (y k) : K))) *
      (Matrix.of (fun y z : Fin r → Fin 4 => ∏ k, (inverseEntry (y k) (z k) : K))) = 1 := by
  classical
  ext x z
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.of_apply, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun k b => (localEntry (x k) b : K) * inverseEntry b (z k))]
  simp only [local_inverse]
  by_cases h : x = z
  · subst z
    simp
  · rw [ite_eq_right h]
    have hn : ¬ ∀ k, x k = z k := fun hh => h (funext hh)
    obtain ⟨k, hk⟩ := not_forall.mp hn
    exact Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right hk)

end PEqualNP.Outside.L_lib_7599

theorem PEqualNP.Outside.L_lib_7599 : ∀ {K : Type} [Field K] (r : ℕ),
  (Matrix.of (fun (x y : Fin r → Fin 4) =>
    if ∀ k : Fin r, (x k).val + (y k).val = 3 ∨ ((x k).val = 3 ∧ (y k).val = 3)
    then (1 : K) else 0)).rank = 4 ^ r := by
  intro K _ r
  classical
  let A : Matrix (Fin r → Fin 4) (Fin r → Fin 4) K :=
    Matrix.of (fun x y => ∏ k, L_lib_7599.localEntry (x k) (y k))
  have hA : A = Matrix.of (fun (x y : Fin r → Fin 4) =>
      if ∀ k : Fin r, (x k).val + (y k).val = 3 ∨ ((x k).val = 3 ∧ (y k).val = 3)
      then (1 : K) else 0) := by
    ext x y
    exact L_lib_7599.tensor_indicator x y
  rw [← hA]
  have hc : Fintype.card (Fin r → Fin 4) = 4 ^ r := by simp
  rw [← hc]
  refine le_antisymm A.rank_le_card_width ?_
  have hm := Matrix.rank_mul_le_left A
    (Matrix.of (fun y z : Fin r → Fin 4 => ∏ k, (L_lib_7599.inverseEntry (y k) (z k) : K)))
  rw [show A * _ = 1 from L_lib_7599.tensor_inverse r, Matrix.rank_one] at hm
  exact hm

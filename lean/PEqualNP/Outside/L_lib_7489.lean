import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7489

open Polynomial Finset

theorem eval_term {p : ℕ} [Fact p.Prime] (x : ZMod p) (b : ℕ) (hb : b < p) :
    (1 : ZMod p) - (x - (b : ZMod p)) ^ (p - 1) = if b = x.val then 1 else 0 := by
  have hp := (Fact.out : p.Prime)
  split_ifs with h
  · subst h
    rw [ZMod.natCast_zmod_val, sub_self, zero_pow (by have := hp.two_le; omega), sub_zero]
  · have hne : x - (b : ZMod p) ≠ 0 := by
      intro h0
      apply h
      have hx : x = (b : ZMod p) := sub_eq_zero.mp h0
      rw [hx, ZMod.val_natCast, Nat.mod_eq_of_lt hb]
    rw [ZMod.pow_card_sub_one_eq_one hne, sub_self]

theorem natDegree_term (p : ℕ) (b : ℕ) :
    ((1 : Polynomial (ZMod p)) - (X - C (b : ZMod p)) ^ (p - 1)).natDegree ≤ p - 1 := by
  refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
  refine (natDegree_pow_le).trans ?_
  calc (p - 1) * (X - C (b : ZMod p)).natDegree ≤ (p - 1) * 1 :=
        Nat.mul_le_mul_left _ (natDegree_X_sub_C_le _)
    _ = p - 1 := by ring

end PEqualNP.Outside.L_lib_7489

open PEqualNP.Outside.L_lib_7489 in
theorem PEqualNP.Outside.L_lib_7489 : ∀ (p : ℕ), Nat.Prime p →
  (Finset.range p).sum (fun b : ℕ => (1 : Polynomial (ZMod p)) - (Polynomial.X - Polynomial.C (b : ZMod p)) ^ (p - 1)) = 1 := by
  intro p hp
  have := Fact.mk hp
  have hp2 := hp.two_le
  apply Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq (Finset.univ : Finset (ZMod p))
  · rw [Finset.card_univ, ZMod.card]
    refine lt_of_le_of_lt (Polynomial.degree_le_of_natDegree_le (n := p - 1) ?_) ?_
    · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
      exact Polynomial.natDegree_sum_le_of_forall_le _ _ (fun b _ => natDegree_term p b)
    · exact_mod_cast (by omega : p - 1 < p)
  · intro x _
    rw [Polynomial.eval_finsetSum, Polynomial.eval_one]
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C]
    rw [Finset.sum_congr rfl (fun b hb => eval_term x b (Finset.mem_range.mp hb))]
    rw [Finset.sum_ite_eq' (Finset.range p) x.val (fun _ => (1 : ZMod p))]
    simp [ZMod.val_lt x]

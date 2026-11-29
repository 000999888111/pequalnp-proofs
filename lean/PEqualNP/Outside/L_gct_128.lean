import Mathlib
import PEqualNP.Defs

open Polynomial

namespace PEqualNP.Outside.L_gct_128

lemma sv_succ_le : ∀ (n : ℕ) (P : ℝ[X]), P.support.card = n → P ≠ 0 →
    P.signVariations + 1 ≤ n := by
  intro n
  induction n with
  | zero =>
    intro P h hP
    exact absurd (Polynomial.card_support_eq_zero.mp h) hP
  | succ n ih =>
    intro P h hP
    have hc := Polynomial.card_support_eraseLead_add_one hP
    have hcard : P.eraseLead.support.card = n := by omega
    by_cases he : P.eraseLead = 0
    · have hm : monomial P.natDegree P.leadingCoeff = P := by
        have h1 := P.eraseLead_add_monomial_natDegree_leadingCoeff
        rw [he, zero_add] at h1
        exact h1
      have h0 : (monomial P.natDegree P.leadingCoeff).signVariations = 0 :=
        signVariations_monomial _ _
      rw [hm] at h0
      omega
    · have h1 := ih P.eraseLead hcard he
      have h2 := P.signVariations_le_eraseLead_succ
      omega

lemma weak_descartes (p : ℝ[X]) (S : Finset ℝ) (hp : p ≠ 0)
    (hS : ∀ x ∈ S, 0 < x ∧ Polynomial.eval x p = 0) : S.card + 1 ≤ p.support.card := by
  have h1 := sv_succ_le _ p rfl hp
  have h2 := p.roots_countP_pos_le_signVariations
  have h3 : S.card ≤ p.roots.countP (0 < ·) := by
    rw [Multiset.countP_eq_card_filter]
    have hsub : S.val ≤ p.roots.filter (0 < ·) := by
      rw [Multiset.le_iff_subset S.nodup]
      intro x hx
      have hx' := hS x (Finset.mem_val.mp hx)
      rw [Multiset.mem_filter, mem_roots hp]
      exact ⟨hx'.2, hx'.1⟩
    exact Multiset.card_le_card hsub
  omega

end PEqualNP.Outside.L_gct_128

theorem PEqualNP.Outside.L_gct_128 : ∀ (p : Polynomial ℝ) (S : Finset ℝ), p ≠ 0 → (∀ x ∈ S, 0 < x ∧ Polynomial.eval x p = 0) → S.card + 1 ≤ p.support.card :=
  fun p S hp hS => PEqualNP.Outside.L_gct_128.weak_descartes p S hp hS

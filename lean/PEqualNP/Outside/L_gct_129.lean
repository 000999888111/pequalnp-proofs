import Mathlib
import PEqualNP.Defs

open Polynomial

namespace PEqualNP.Outside.L_gct_129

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

lemma coeff_comp_neg (p : ℝ[X]) (n : ℕ) :
    (p.comp (-X)).coeff n = (-1) ^ n * p.coeff n := by
  have hX : (-X : ℝ[X]) = C (-1) * X := by simp
  induction p using Polynomial.induction_on' with
  | add r s hr hs => simp [add_comp, hr, hs, mul_add]
  | monomial k a =>
    rw [monomial_comp, hX, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow,
      coeff_monomial, Finsupp.single_apply]
    by_cases h : n = k
    · subst h
      simp [mul_comm]
    · have h' : ¬ k = n := fun e => h e.symm
      simp [h, h']

lemma support_le (g : ℤ[X]) :
    ((g.map (Int.castRingHom ℝ)).comp (-X)).support.card ≤ g.support.card := by
  apply Finset.card_le_card
  intro n hn
  rw [mem_support_iff, coeff_comp_neg, coeff_map] at hn
  rw [mem_support_iff]
  intro h
  apply hn
  simp [h]

lemma main (M N : ℕ) (g : ℤ[X]) (hM : 1 ≤ M) (hg : g ≠ 0)
    (hdvd : (∏ j ∈ Finset.range N, (Polynomial.X + Polynomial.C ((j : ℤ) + 1))) ∣ g ^ M) :
    N + 1 ≤ g.support.card := by
  have hq : (g.map (Int.castRingHom ℝ)).comp (-X) ≠ 0 := by
    intro h
    rw [comp_neg_X_eq_zero_iff, Polynomial.map_eq_zero_iff Int.cast_injective] at h
    exact hg h
  have hroot : ∀ j ∈ Finset.range N, eval (-((j : ℤ) + 1)) g = 0 := by
    intro j hj
    have h1 : (X + C ((j : ℤ) + 1)) ∣ g ^ M :=
      (Finset.dvd_prod_of_mem (fun j : ℕ => (X + C ((j : ℤ) + 1) : ℤ[X])) hj).trans hdvd
    have h2 : eval (-((j : ℤ) + 1)) (g ^ M) = 0 := by
      obtain ⟨r, hr⟩ := h1
      rw [hr]
      simp
    rw [eval_pow] at h2
    exact (pow_eq_zero_iff (by omega)).mp h2
  have hinj : Function.Injective (fun j : ℕ => (j : ℝ) + 1) := by
    intro a b h
    simpa using h
  have hcard : ((Finset.range N).image (fun j : ℕ => (j : ℝ) + 1)).card = N := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hS : ∀ x ∈ (Finset.range N).image (fun j : ℕ => (j : ℝ) + 1),
      0 < x ∧ eval x ((g.map (Int.castRingHom ℝ)).comp (-X)) = 0 := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    refine ⟨by positivity, ?_⟩
    have e : eval ((j : ℝ) + 1) (-X : ℝ[X]) = ((-((j : ℤ) + 1) : ℤ) : ℝ) := by
      simp
    rw [eval_comp, e, eval_intCast_map, Int.cast_id, hroot j hj]
    simp
  have h1 := weak_descartes _ _ hq hS
  have h2 := support_le g
  omega

end PEqualNP.Outside.L_gct_129

theorem PEqualNP.Outside.L_gct_129 : ∀ (M N : ℕ) (g : Polynomial ℤ), 1 ≤ M → g ≠ 0 → (∏ j ∈ Finset.range N, (Polynomial.X + Polynomial.C ((j : ℤ) + 1))) ∣ g ^ M → N + 1 ≤ g.support.card :=
  fun M N g hM hg hdvd => PEqualNP.Outside.L_gct_129.main M N g hM hg hdvd

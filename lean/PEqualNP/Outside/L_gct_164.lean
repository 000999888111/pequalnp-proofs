import Mathlib
import PEqualNP.Defs

open Polynomial

namespace PEqualNP.Outside.L_gct_164

lemma rolle_count (f f' : ℝ → ℝ) (hf : ∀ x, 0 < x → HasDerivAt f (f' x) x) (S : Finset ℝ) :
    (∀ x ∈ S, 0 < x ∧ f x = 0) →
    ∃ S' : Finset ℝ, (∀ x ∈ S', 0 < x ∧ f' x = 0 ∧ ∃ y ∈ S, x < y) ∧ S.card ≤ S'.card + 1 := by
  induction S using Finset.induction_on_max with
  | empty =>
    intro _
    exact ⟨∅, by simp, by simp⟩
  | insert a s has ih =>
    intro hS
    obtain ⟨S', hS', hc⟩ := ih (fun x hx => hS x (Finset.mem_insert_of_mem hx))
    have ha := hS a (Finset.mem_insert_self a s)
    by_cases hs : s.Nonempty
    · have hm := s.max'_mem hs
      have hm0 := hS (s.max' hs) (Finset.mem_insert_of_mem hm)
      have hma : s.max' hs < a := has _ hm
      obtain ⟨ξ, hξ, hξ0⟩ := exists_hasDerivAt_eq_zero (f := f) (f' := f') hma
        (fun x hx => (hf x (lt_of_lt_of_le hm0.1 hx.1)).continuousAt.continuousWithinAt)
        (by rw [hm0.2, ha.2]) (fun x hx => hf x (lt_trans hm0.1 hx.1))
      have hnot : ξ ∉ S' := by
        intro h
        obtain ⟨_, _, y, hy, hxy⟩ := hS' ξ h
        have h3 := s.le_max' y hy
        have h4 := hξ.1
        linarith
      refine ⟨insert ξ S', ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with hxe | hx
        · rw [hxe]
          exact ⟨lt_trans hm0.1 hξ.1, hξ0, a, Finset.mem_insert_self a s, hξ.2⟩
        · obtain ⟨h1, h2, y, hy, hxy⟩ := hS' x hx
          exact ⟨h1, h2, y, Finset.mem_insert_of_mem hy, hxy⟩
      · rw [Finset.card_insert_of_notMem hnot,
          Finset.card_insert_of_notMem (fun h => lt_irrefl a (has a h))]
        omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      exact ⟨∅, by simp, by simp⟩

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

lemma mono2 (a s : ℝ) (m : ℕ) :
    X ^ 2 * derivative (derivative (C a * X ^ m : ℝ[X]))
      + C (1 - (m : ℝ) - s) * X * derivative (C a * X ^ m : ℝ[X])
      + C ((m : ℝ) * s) * (C a * X ^ m) = 0 := by
  rcases m with _ | _ | m <;>
    simp only [derivative_mul, derivative_C, derivative_X_pow, derivative_X, derivative_one,
      Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_tsub_cancel_right, pow_zero, pow_one,
      map_sub, map_mul, map_add, map_one, map_zero, zero_mul, mul_zero, zero_add, add_zero,
      sub_zero, derivative_zero, derivative_add, mul_one, one_mul, sub_self] <;>
    ring

lemma F2 (a b : ℝ) (m n : ℕ) :
    X ^ 2 * derivative (derivative (C a * X ^ m + C b * X ^ n : ℝ[X]))
      + C (1 - (m : ℝ) - (n : ℝ)) * X * derivative (C a * X ^ m + C b * X ^ n : ℝ[X])
      + C ((m : ℝ) * (n : ℝ)) * (C a * X ^ m + C b * X ^ n) = 0 := by
  have h1 := mono2 a (n : ℝ) m
  have h2 := mono2 b (m : ℝ) n
  have e1 : (1 - (n : ℝ) - (m : ℝ)) = 1 - (m : ℝ) - (n : ℝ) := by ring
  have e2 : (n : ℝ) * (m : ℝ) = (m : ℝ) * (n : ℝ) := by ring
  rw [e1, e2] at h2
  simp only [derivative_add]
  linear_combination h1 + h2

lemma ident (p q : ℝ[X]) (u v : ℝ)
    (hp : X ^ 2 * derivative (derivative p) + C u * X * derivative p + C v * p = 0) :
    X ^ 2 * derivative (p * derivative q - derivative p * q)
      + C u * X * (p * derivative q - derivative p * q)
      = p * (X ^ 2 * derivative (derivative q) + C u * X * derivative q + C v * q) := by
  simp only [derivative_sub, derivative_mul]
  linear_combination (-q) * hp

lemma supp (q : ℝ[X]) (u v : ℝ) :
    (X ^ 2 * derivative (derivative q) + C u * X * derivative q + C v * q).support
      ⊆ q.support := by
  intro j hj
  rw [mem_support_iff] at hj ⊢
  intro h0
  apply hj
  have e : C u * X * derivative q = C u * (X ^ 1 * derivative q) := by
    rw [pow_one, mul_assoc]
  rw [e, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow_mul',
    h0, mul_zero, add_zero]
  have t1 : (if 2 ≤ j then (derivative (derivative q)).coeff (j - 2) else 0) = 0 := by
    split_ifs with h2
    · rw [coeff_derivative, coeff_derivative]
      have h3 : j - 2 + 1 + 1 = j := by omega
      rw [h3, h0]
      simp
    · rfl
  have t2 : (if 1 ≤ j then (derivative q).coeff (j - 1) else 0) = 0 := by
    split_ifs with h1
    · rw [coeff_derivative]
      have h3 : j - 1 + 1 = j := by omega
      rw [h3, h0]
      simp
    · rfl
  rw [t1, t2]
  simp

lemma core (p q : ℝ[X]) (k t : ℕ) (v : ℝ) (S : Finset ℝ)
    (hF2 : X ^ 2 * derivative (derivative p) + C (-(k : ℝ)) * X * derivative p + C v * p = 0)
    (hps : p.support.card ≤ 2) (hq : q.support.card ≤ t)
    (hW : p * derivative q - derivative p * q ≠ 0)
    (hS : ∀ x ∈ S, 0 < x ∧ eval x (p * derivative q - derivative p * q) = 0) :
    S.card ≤ t + 1 := by
  have hid := ident p q _ _ hF2
  obtain ⟨W, hWd⟩ : ∃ W : ℝ[X], W = p * derivative q - derivative p * q := ⟨_, rfl⟩
  obtain ⟨qt, hqt⟩ : ∃ qt : ℝ[X], qt = X ^ 2 * derivative (derivative q)
      + C (-(k : ℝ)) * X * derivative q + C v * q := ⟨_, rfl⟩
  rw [← hWd] at hW hS hid
  rw [← hqt] at hid
  have hder : ∀ x : ℝ, 0 < x → HasDerivAt (fun y : ℝ => eval y W / y ^ k)
      ((fun y : ℝ => (eval y (derivative W) * y ^ k - eval y W * ((k : ℝ) * y ^ (k - 1)))
        / (y ^ k) ^ 2) x) x := by
    intro x hx
    exact (W.hasDerivAt x).fun_div (hasDerivAt_pow k x) (pow_ne_zero k hx.ne')
  obtain ⟨S', hS', hcard⟩ := rolle_count _ _ hder S
    (fun x hx => ⟨(hS x hx).1, by
      show eval x W / x ^ k = 0
      rw [(hS x hx).2, zero_div]⟩)
  have hroot : ∀ x ∈ S', eval x (p * qt) = 0 := by
    intro x hx
    obtain ⟨hx0, hx1, -⟩ := hS' x hx
    have hx1' : (eval x (derivative W) * x ^ k - eval x W * ((k : ℝ) * x ^ (k - 1)))
        / (x ^ k) ^ 2 = 0 := hx1
    have hne : (x ^ k) ^ 2 ≠ 0 := pow_ne_zero 2 (pow_ne_zero k hx0.ne')
    have hnum : eval x (derivative W) * x ^ k - eval x W * ((k : ℝ) * x ^ (k - 1)) = 0 := by
      rcases div_eq_zero_iff.1 hx1' with h | h
      · exact h
      · exact absurd h hne
    have hxk : (k : ℝ) * x ^ (k - 1) * x = (k : ℝ) * x ^ k := by
      rcases k with _ | k
      · simp
      · simp [pow_succ, mul_assoc]
    have h3 : x ^ k * (x * eval x (derivative W) - (k : ℝ) * eval x W) = 0 := by
      linear_combination x * hnum + eval x W * hxk
    have h4 : x * eval x (derivative W) - (k : ℝ) * eval x W = 0 := by
      rcases mul_eq_zero.1 h3 with h | h
      · exact absurd h (pow_ne_zero k hx0.ne')
      · exact h
    rw [← hid]
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]
    linear_combination x * h4
  by_cases hqt0 : qt = 0
  · have hD : X ^ 2 * derivative W + C (-(k : ℝ)) * X * W = 0 := by
      rw [hid, hqt0, mul_zero]
    have hsup : W.support ⊆ {k} := by
      intro j hj
      rw [mem_support_iff] at hj
      rw [Finset.mem_singleton]
      by_contra hjk
      apply hj
      have hc : (X * (X * derivative W + C (-(k : ℝ)) * W)).coeff (j + 1) = 0 := by
        have e : X * (X * derivative W + C (-(k : ℝ)) * W)
            = X ^ 2 * derivative W + C (-(k : ℝ)) * X * W := by ring
        rw [e, hD, coeff_zero]
      rw [coeff_X_mul, coeff_add, coeff_C_mul] at hc
      have hj' : (X * derivative W).coeff j = (j : ℝ) * W.coeff j := by
        rcases j with _ | i
        · simp
        · rw [coeff_X_mul, coeff_derivative]
          push_cast
          ring
      rw [hj'] at hc
      have h5 : ((j : ℝ) - (k : ℝ)) * W.coeff j = 0 := by linear_combination hc
      rcases mul_eq_zero.1 h5 with h | h
      · exfalso
        apply hjk
        have h6 : (j : ℝ) = (k : ℝ) := by linarith
        exact_mod_cast h6
      · exact h
    have hc1 : W.support.card ≤ 1 := (Finset.card_le_card hsup).trans (by simp)
    have hwd := weak_descartes W S hW hS
    omega
  · have hp0 : p ≠ 0 := by
      rintro rfl
      apply hW
      rw [hWd]
      simp
    have hA := weak_descartes p (S'.filter (fun x => eval x p = 0)) hp0
      (fun x hx => ⟨(hS' x (Finset.mem_filter.1 hx).1).1, (Finset.mem_filter.1 hx).2⟩)
    have hB := weak_descartes qt (S'.filter (fun x => eval x qt = 0)) hqt0
      (fun x hx => ⟨(hS' x (Finset.mem_filter.1 hx).1).1, (Finset.mem_filter.1 hx).2⟩)
    have hsub : S' ⊆ S'.filter (fun x => eval x p = 0) ∪ S'.filter (fun x => eval x qt = 0) := by
      intro x hx
      have h := hroot x hx
      rw [eval_mul] at h
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases mul_eq_zero.1 h with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
    have h6 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h7 : qt.support.card ≤ q.support.card :=
      Finset.card_le_card (by rw [hqt]; exact supp q _ _)
    omega

theorem main : ∀ (a b : ℝ) (m n t : ℕ) (q : Polynomial ℝ) (S : Finset ℝ), a ≠ 0 → b ≠ 0 → m ≠ n → q.support.card ≤ t → ((Polynomial.C a * Polynomial.X ^ m + Polynomial.C b * Polynomial.X ^ n : Polynomial ℝ) * Polynomial.derivative q - Polynomial.derivative (Polynomial.C a * Polynomial.X ^ m + Polynomial.C b * Polynomial.X ^ n : Polynomial ℝ) * q) ≠ 0 → (∀ x ∈ S, 0 < x ∧ Polynomial.eval x ((Polynomial.C a * Polynomial.X ^ m + Polynomial.C b * Polynomial.X ^ n : Polynomial ℝ) * Polynomial.derivative q - Polynomial.derivative (Polynomial.C a * Polynomial.X ^ m + Polynomial.C b * Polynomial.X ^ n : Polynomial ℝ) * q) = 0) → S.card ≤ t + 1 := by
  intro a b m n t q S ha hb hmn hq hW hS
  obtain ⟨k, hk⟩ : ∃ k : ℕ, m + n = k + 1 := ⟨m + n - 1, by omega⟩
  have hkR : (1 - (m : ℝ) - (n : ℝ)) = -(k : ℝ) := by
    have h : ((m + n : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) := by rw [hk]
    push_cast at h
    linarith
  have hF := F2 a b m n
  rw [hkR] at hF
  exact core _ q k t _ S hF (card_support_binomial hmn ha hb).le hq hW hS

end PEqualNP.Outside.L_gct_164

theorem PEqualNP.Outside.L_gct_164 : ∀ (a b : ℝ) (m n t : ℕ) (q : Polynomial ℝ) (S : Finset ℝ), a ≠ 0 → b ≠ 0 → m ≠ n → q.support.card ≤ t → ((Polynomial.C a * Polynomial.X ^ m + Polynomial.C b * Polynomial.X ^ n : Polynomial ℝ) * Polynomial.derivative q - Polynomial.derivative (Polynomial.C a * Polynomial.X ^ m + Polynomial.C b * Polynomial.X ^ n : Polynomial ℝ) * q) ≠ 0 → (∀ x ∈ S, 0 < x ∧ Polynomial.eval x ((Polynomial.C a * Polynomial.X ^ m + Polynomial.C b * Polynomial.X ^ n : Polynomial ℝ) * Polynomial.derivative q - Polynomial.derivative (Polynomial.C a * Polynomial.X ^ m + Polynomial.C b * Polynomial.X ^ n : Polynomial ℝ) * q) = 0) → S.card ≤ t + 1 :=
  PEqualNP.Outside.L_gct_164.main

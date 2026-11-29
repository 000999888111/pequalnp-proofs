import Mathlib
import PEqualNP.Defs

open Polynomial

namespace PEqualNP.Outside.L_gct_174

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

lemma gr (U V : ℝ[X]) (E : Finset ℝ) (hE : ∀ x : ℝ, 0 < x → eval x V = 0 → x ∈ E)
    (S : Finset ℝ) :
    (∀ x ∈ S, 0 < x ∧ eval x U = 0) →
    ∃ S' : Finset ℝ, (∀ x ∈ S', 0 < x ∧ eval x (derivative U * V - U * derivative V) = 0
        ∧ ∃ y ∈ S, x < y) ∧
      S.card ≤ S'.card + (E.filter (fun e => ∃ y ∈ S, e ≤ y)).card + 1 := by
  induction S using Finset.induction_on_max with
  | empty =>
    intro _
    exact ⟨∅, by simp, by simp⟩
  | insert a s has ih =>
    intro hS
    obtain ⟨S', hS', hc⟩ := ih (fun x hx => hS x (Finset.mem_insert_of_mem hx))
    have ha := hS a (Finset.mem_insert_self a s)
    have hmono : E.filter (fun e => ∃ y ∈ s, e ≤ y) ⊆
        E.filter (fun e => ∃ y ∈ insert a s, e ≤ y) := by
      intro e he
      rw [Finset.mem_filter] at he ⊢
      obtain ⟨h1, y, hy, hey⟩ := he
      exact ⟨h1, y, Finset.mem_insert_of_mem hy, hey⟩
    have hcm := Finset.card_le_card hmono
    have hcs : (insert a s).card = s.card + 1 :=
      Finset.card_insert_of_notMem (fun h => lt_irrefl a (has a h))
    have hlift : ∀ x ∈ S', 0 < x ∧ eval x (derivative U * V - U * derivative V) = 0
        ∧ ∃ y ∈ insert a s, x < y := by
      intro x hx
      obtain ⟨h1, h2, y, hy, hxy⟩ := hS' x hx
      exact ⟨h1, h2, y, Finset.mem_insert_of_mem hy, hxy⟩
    by_cases hs : s.Nonempty
    · have hm := s.max'_mem hs
      have hm0 := hS (s.max' hs) (Finset.mem_insert_of_mem hm)
      have hma : s.max' hs < a := has _ hm
      have hlt : ∀ x ∈ S', x < s.max' hs := by
        intro x hx
        obtain ⟨_, _, y, hy, hxy⟩ := hS' x hx
        exact lt_of_lt_of_le hxy (s.le_max' y hy)
      by_cases hex : ∃ e ∈ E, s.max' hs < e ∧ e ≤ a
      · obtain ⟨e, heE, he1, he2⟩ := hex
        refine ⟨S', hlift, ?_⟩
        have hnot : e ∉ E.filter (fun e => ∃ y ∈ s, e ≤ y) := by
          intro h
          obtain ⟨_, y, hy, hey⟩ := Finset.mem_filter.1 h
          have h3 := s.le_max' y hy
          linarith
        have hsub : insert e (E.filter (fun e => ∃ y ∈ s, e ≤ y)) ⊆
            E.filter (fun e => ∃ y ∈ insert a s, e ≤ y) := by
          intro z hz
          rcases Finset.mem_insert.1 hz with hze | hz
          · rw [hze]
            exact Finset.mem_filter.2 ⟨heE, a, Finset.mem_insert_self a s, he2⟩
          · exact hmono hz
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hnot] at h1
        omega
      · by_cases hM : eval (s.max' hs) V = 0
        · refine ⟨insert (s.max' hs) S', ?_, ?_⟩
          · intro x hx
            rcases Finset.mem_insert.1 hx with hxe | hx
            · rw [hxe]
              refine ⟨hm0.1, ?_, a, Finset.mem_insert_self a s, hma⟩
              rw [eval_sub, eval_mul, eval_mul, hM, hm0.2]
              ring
            · exact hlift x hx
          · rw [Finset.card_insert_of_notMem (fun h => lt_irrefl _ (hlt _ h))]
            omega
        · have hv : ∀ x ∈ Set.Icc (s.max' hs) a, eval x V ≠ 0 := by
            intro x hx h0
            have hxpos : 0 < x := lt_of_lt_of_le hm0.1 hx.1
            have hxE := hE x hxpos h0
            rcases eq_or_lt_of_le hx.1 with h | h
            · rw [← h] at h0
              exact hM h0
            · exact hex ⟨x, hxE, h, hx.2⟩
          obtain ⟨ξ, hξ, hξ0⟩ := exists_hasDerivAt_eq_zero
            (f := fun x => eval x U / eval x V)
            (f' := fun x => (eval x (derivative U) * eval x V - eval x U * eval x (derivative V))
              / (eval x V) ^ 2) hma
            (fun x hx => ((U.hasDerivAt x).fun_div (V.hasDerivAt x)
              (hv x hx)).continuousAt.continuousWithinAt)
            (by
              show eval (s.max' hs) U / eval (s.max' hs) V = eval a U / eval a V
              rw [hm0.2, ha.2, zero_div, zero_div])
            (fun x hx => (U.hasDerivAt x).fun_div (V.hasDerivAt x) (hv x ⟨hx.1.le, hx.2.le⟩))
          have hξv := hv ξ ⟨hξ.1.le, hξ.2.le⟩
          have hξ0' : (eval ξ (derivative U) * eval ξ V - eval ξ U * eval ξ (derivative V))
              / (eval ξ V) ^ 2 = 0 := hξ0
          have hnum : eval ξ (derivative U) * eval ξ V - eval ξ U * eval ξ (derivative V) = 0 := by
            rcases div_eq_zero_iff.1 hξ0' with h | h
            · exact h
            · exact absurd h (pow_ne_zero 2 hξv)
          have hξM := hξ.1
          refine ⟨insert ξ S', ?_, ?_⟩
          · intro x hx
            rcases Finset.mem_insert.1 hx with hxe | hx
            · rw [hxe]
              refine ⟨lt_trans hm0.1 hξ.1, ?_, a, Finset.mem_insert_self a s, hξ.2⟩
              rw [eval_sub, eval_mul, eval_mul]
              exact hnum
            · exact hlift x hx
          · have hξn : ξ ∉ S' := by
              intro h
              have h3 := hlt _ h
              linarith
            rw [Finset.card_insert_of_notMem hξn]
            omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      exact ⟨∅, by simp, by simp⟩

lemma gr' (U V : ℝ[X]) (E : Finset ℝ) (hE : ∀ x : ℝ, 0 < x → eval x V = 0 → x ∈ E)
    (S : Finset ℝ) (hS : ∀ x ∈ S, 0 < x ∧ eval x U = 0) :
    ∃ S' : Finset ℝ, (∀ x ∈ S', 0 < x ∧ eval x (derivative U * V - U * derivative V) = 0) ∧
      S.card ≤ S'.card + E.card + 1 := by
  obtain ⟨S', h1, h2⟩ := gr U V E hE S hS
  have h3 := Finset.card_filter_le E (fun e => ∃ y ∈ S, e ≤ y)
  exact ⟨S', fun x hx => ⟨(h1 x hx).1, (h1 x hx).2.1⟩, by omega⟩

lemma core (W p Pa G2 : ℝ[X]) (a : ℕ) (hW : W ≠ 0) (hp : p ≠ 0) (hPa : Pa ≠ 0) (hG : G2 ≠ 0)
    (hid : (X ^ a * Pa) * derivative (X * W) - derivative (X ^ a * Pa) * (X * W)
      = -(X ^ a * p * G2)) :
    (W.roots.toFinset.filter (fun x : ℝ => 0 < x)).card ≤
      (p.roots.toFinset.filter (fun x : ℝ => 0 < x)).card
      + (Pa.roots.toFinset.filter (fun x : ℝ => 0 < x)).card + 1
      + (G2.roots.toFinset.filter (fun x : ℝ => 0 < x)).card := by
  have hE : ∀ x : ℝ, 0 < x → eval x (X ^ a * Pa) = 0 →
      x ∈ Pa.roots.toFinset.filter (fun x : ℝ => 0 < x) := by
    intro x hx h
    rw [eval_mul, eval_pow, eval_X] at h
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h (pow_ne_zero a hx.ne')
    · rw [Finset.mem_filter, Multiset.mem_toFinset, mem_roots hPa]
      exact ⟨h, hx⟩
  obtain ⟨S', hS', hc⟩ := gr' (X * W) (X ^ a * Pa) _ hE
    (W.roots.toFinset.filter (fun x : ℝ => 0 < x)) (by
      intro x hx
      rw [Finset.mem_filter, Multiset.mem_toFinset, mem_roots hW] at hx
      exact ⟨hx.2, by rw [eval_mul, (hx.1 : eval x W = 0), mul_zero]⟩)
  have hsub : S' ⊆ p.roots.toFinset.filter (fun x : ℝ => 0 < x)
      ∪ G2.roots.toFinset.filter (fun x : ℝ => 0 < x) := by
    intro x hx
    obtain ⟨hx0, hx1⟩ := hS' x hx
    have e : derivative (X * W) * (X ^ a * Pa) - (X * W) * derivative (X ^ a * Pa)
        = -(X ^ a * p * G2) := by
      rw [← hid]
      ring
    rw [e, eval_neg, eval_mul, eval_mul, eval_pow, eval_X, neg_eq_zero] at hx1
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Multiset.mem_toFinset,
      Multiset.mem_toFinset, mem_roots hp, mem_roots hG]
    rcases mul_eq_zero.1 hx1 with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd h (pow_ne_zero a hx0.ne')
      · exact Or.inl ⟨h, hx0⟩
    · exact Or.inr ⟨h, hx0⟩
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

lemma id172 : ∀ (a : ℕ) (p q : Polynomial ℝ), (Polynomial.X ^ a * (Polynomial.C (a : ℝ) * p - Polynomial.X * Polynomial.derivative p)) * Polynomial.derivative (Polynomial.X * (p * Polynomial.derivative q - Polynomial.derivative p * q)) - Polynomial.derivative (Polynomial.X ^ a * (Polynomial.C (a : ℝ) * p - Polynomial.X * Polynomial.derivative p)) * (Polynomial.X * (p * Polynomial.derivative q - Polynomial.derivative p * q)) = - (Polynomial.X ^ a * p * ((Polynomial.C (a : ℝ) * p - Polynomial.X * Polynomial.derivative p) * Polynomial.derivative (Polynomial.C (a : ℝ) * q - Polynomial.X * Polynomial.derivative q) - Polynomial.derivative (Polynomial.C (a : ℝ) * p - Polynomial.X * Polynomial.derivative p) * (Polynomial.C (a : ℝ) * q - Polynomial.X * Polynomial.derivative q))) := by
  intro a p q
  rcases a with _ | k
  · simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
      Polynomial.derivative_X, Polynomial.derivative_C, Nat.cast_zero, map_zero, pow_zero,
      Polynomial.derivative_one]
    ring
  · simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
      Polynomial.derivative_X, Polynomial.derivative_C, Nat.cast_add, Nat.cast_one, add_tsub_cancel_right, map_add, map_one]
    ring

lemma posroots (p : ℝ[X]) (hp : p ≠ 0) :
    ∀ x ∈ p.roots.toFinset.filter (fun x : ℝ => 0 < x), 0 < x ∧ eval x p = 0 := by
  intro x hx
  rw [Finset.mem_filter, Multiset.mem_toFinset, mem_roots hp] at hx
  exact ⟨hx.2, hx.1⟩

lemma coefXd (W : ℝ[X]) (j : ℕ) : (X * derivative W).coeff j = (j : ℝ) * W.coeff j := by
  rcases j with _ | i
  · simp
  · rw [coeff_X_mul, coeff_derivative]
    push_cast
    ring

lemma coefPa (a : ℕ) (p : ℝ[X]) (j : ℕ) :
    (C (a : ℝ) * p - X * derivative p).coeff j = ((a : ℝ) - (j : ℝ)) * p.coeff j := by
  rw [coeff_sub, coeff_C_mul, coefXd]
  ring

lemma suppQ (a : ℕ) (q : ℝ[X]) : (C (a : ℝ) * q - X * derivative q).support ⊆ q.support := by
  intro j hj
  rw [mem_support_iff] at hj ⊢
  intro h0
  apply hj
  rw [coefPa, h0, mul_zero]

lemma suppPa_eq (a : ℕ) (p : ℝ[X]) :
    (C (a : ℝ) * p - X * derivative p).support = p.support.erase a := by
  ext j
  rw [mem_support_iff, Finset.mem_erase, mem_support_iff, coefPa]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro hja
      apply h
      rw [hja, sub_self, zero_mul]
    · intro h0
      apply h
      rw [h0, mul_zero]
  · rintro ⟨hja, hj⟩
    exact mul_ne_zero (sub_ne_zero.2 (fun e => hja (Nat.cast_injective e).symm)) hj

lemma wr0 (U V : ℝ[X]) (hU : U ≠ 0) (h : U * derivative V = derivative U * V) (x : ℝ)
    (hUx : eval x U = 0) : eval x V = 0 := by
  obtain ⟨U1, hU1, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd U hU x
  have hpos : 0 < rootMultiplicity x U := (rootMultiplicity_pos hU).2 hUx
  obtain ⟨m, hm⟩ : ∃ m, rootMultiplicity x U = m + 1 := ⟨rootMultiplicity x U - 1, by omega⟩
  rw [hm] at hU1
  have hU1x : eval x U1 ≠ 0 := fun h0 => hnd (dvd_iff_isRoot.2 h0)
  have hd : derivative U
      = (X - C x) ^ m * (C ((m : ℝ) + 1) * U1 + (X - C x) * derivative U1) := by
    rw [hU1]
    simp only [derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C,
      sub_zero, mul_one, add_tsub_cancel_right, Nat.cast_add, Nat.cast_one, map_add, map_one]
    ring
  have hk : (X - C x) ^ m * ((X - C x) * U1 * derivative V)
      = (X - C x) ^ m * ((C ((m : ℝ) + 1) * U1 + (X - C x) * derivative U1) * V) := by
    linear_combination (-(derivative V)) * hU1 + h + V * hd
  have hne : (X - C x) ^ m ≠ 0 := pow_ne_zero m (X_sub_C_ne_zero x)
  have hk2 := mul_left_cancel₀ hne hk
  have hk3 := congrArg (eval x) hk2
  simp only [eval_mul, eval_add, eval_sub, eval_X, eval_C, sub_self, zero_mul, mul_zero, add_zero] at hk3
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  rcases mul_eq_zero.1 hk3.symm with h3 | h3
  · exact absurd h3 (mul_ne_zero hm1 hU1x)
  · exact h3

lemma base (t : ℕ) (p q : ℝ[X]) (hp : p.support.card = 1) (hq : q.support.card ≤ t)
    (hW : p * derivative q - derivative p * q ≠ 0) :
    ((p * derivative q - derivative p * q).roots.toFinset.filter (fun x : ℝ => 0 < x)).card + 1
      ≤ t := by
  obtain ⟨k, c, hc, rfl⟩ := card_support_eq_one.1 hp
  have hid : X * (C c * X ^ k * derivative q - derivative (C c * X ^ k) * q)
      = -(C c * X ^ k * (C (k : ℝ) * q - X * derivative q)) := by
    rcases k with _ | k
    · simp only [pow_zero, mul_one, derivative_C, zero_mul, sub_zero, Nat.cast_zero, map_zero]
      ring
    · simp only [derivative_mul, derivative_C, derivative_X_pow, zero_mul, zero_add,
        Nat.cast_add, Nat.cast_one, add_tsub_cancel_right, map_add, map_one]
      ring
  have hR : C (k : ℝ) * q - X * derivative q ≠ 0 := by
    intro h0
    apply hW
    have h1 : X * (C c * X ^ k * derivative q - derivative (C c * X ^ k) * q) = 0 := by
      rw [hid, h0]
      simp
    rcases mul_eq_zero.1 h1 with h | h
    · exact absurd h X_ne_zero
    · exact h
  have hd := weak_descartes (C (k : ℝ) * q - X * derivative q)
    ((C c * X ^ k * derivative q - derivative (C c * X ^ k) * q).roots.toFinset.filter
      (fun x : ℝ => 0 < x)) hR (by
    intro x hx
    obtain ⟨hx0, hx1⟩ := posroots _ hW x hx
    refine ⟨hx0, ?_⟩
    have h1 := congrArg (eval x) hid
    rw [eval_mul, eval_X, hx1, mul_zero, eval_neg, eval_mul, eval_mul, eval_C, eval_pow,
      eval_X] at h1
    have h2 : c * x ^ k * eval x (C (k : ℝ) * q - X * derivative q) = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd h (mul_ne_zero hc (pow_ne_zero k hx0.ne'))
    · exact h)
  have h7 := Finset.card_le_card (suppQ k q)
  omega

lemma ind (t : ℕ) : ∀ (s0 : ℕ) (p q : ℝ[X]), p.support.card = s0 + 1 → q.support.card ≤ t →
    (p * derivative q - derivative p * q) ≠ 0 →
    ((p * derivative q - derivative p * q).roots.toFinset.filter (fun x : ℝ => 0 < x)).card
      + (s0 + 1) + 1 ≤ t + (s0 + 1) ^ 2 := by
  intro s0
  induction s0 with
  | zero =>
    intro p q hp hq hW
    have h := base t p q hp hq hW
    simp only [zero_add, one_pow]
    omega
  | succ s0 ih =>
    intro p q hp hq hW
    have hp0 : p ≠ 0 := by
      rintro rfl
      apply hW
      simp
    obtain ⟨a, ha⟩ : p.support.Nonempty := Finset.card_pos.1 (by omega)
    have hPs : (C (a : ℝ) * p - X * derivative p).support.card = s0 + 1 := by
      have h1 := Finset.card_erase_of_mem ha
      rw [suppPa_eq]
      omega
    have hPa0 : C (a : ℝ) * p - X * derivative p ≠ 0 := by
      intro h
      rw [h] at hPs
      simp at hPs
    have hQs : (C (a : ℝ) * q - X * derivative q).support.card ≤ t :=
      (Finset.card_le_card (suppQ a q)).trans hq
    have hdp := weak_descartes p (p.roots.toFinset.filter (fun x : ℝ => 0 < x)) hp0
      (posroots p hp0)
    have hdPa := weak_descartes _
      ((C (a : ℝ) * p - X * derivative p).roots.toFinset.filter (fun x : ℝ => 0 < x)) hPa0
      (posroots _ hPa0)
    have hsq : (s0 + 1 + 1) ^ 2 = (s0 + 1) ^ 2 + 2 * s0 + 3 := by ring
    by_cases hG : ((C (a : ℝ) * p - X * derivative p)
        * derivative (C (a : ℝ) * q - X * derivative q)
        - derivative (C (a : ℝ) * p - X * derivative p) * (C (a : ℝ) * q - X * derivative q)) = 0
    · have hwr : ∀ x : ℝ, 0 < x → eval x (p * derivative q - derivative p * q) = 0 →
          eval x (C (a : ℝ) * p - X * derivative p) = 0 := by
        intro x hx h0
        have h172 := id172 a p q
        rw [hG] at h172
        have hUV : (X * (p * derivative q - derivative p * q))
            * derivative (X ^ a * (C (a : ℝ) * p - X * derivative p))
            = derivative (X * (p * derivative q - derivative p * q))
              * (X ^ a * (C (a : ℝ) * p - X * derivative p)) := by
          linear_combination (-1 : ℝ[X]) * h172
        have hXW : X * (p * derivative q - derivative p * q) ≠ 0 := mul_ne_zero X_ne_zero hW
        have h1 := wr0 _ _ hXW hUV x (by rw [eval_mul, h0, mul_zero])
        rw [eval_mul, eval_pow, eval_X] at h1
        rcases mul_eq_zero.1 h1 with h | h
        · exact absurd h (pow_ne_zero a hx.ne')
        · exact h
      have hsub : (p * derivative q - derivative p * q).roots.toFinset.filter
          (fun x : ℝ => 0 < x) ⊆
          (C (a : ℝ) * p - X * derivative p).roots.toFinset.filter (fun x : ℝ => 0 < x) := by
        intro x hx
        obtain ⟨hx0, hx1⟩ := posroots _ hW x hx
        rw [Finset.mem_filter, Multiset.mem_toFinset, mem_roots hPa0]
        exact ⟨hwr x hx0 hx1, hx0⟩
      have h1 := Finset.card_le_card hsub
      rw [hsq]
      generalize (s0 + 1) ^ 2 = A
      omega
    · have h173 := core _ p _ _ a hW hp0 hPa0 hG (id172 a p q)
      have hih := ih _ _ hPs hQs hG
      rw [hsq]
      generalize (s0 + 1) ^ 2 = A at hih ⊢
      omega

theorem main : ∀ (s t : ℕ) (p q : Polynomial ℝ), p.support.card = s → q.support.card ≤ t → 1 ≤ s → (p * Polynomial.derivative q - Polynomial.derivative p * q) ≠ 0 → (((p * Polynomial.derivative q - Polynomial.derivative p * q)).roots.toFinset.filter (fun x : ℝ => 0 < x)).card + s + 1 ≤ t + s ^ 2 := by
  intro s t p q hp hq hs hW
  obtain ⟨s0, rfl⟩ : ∃ s0, s = s0 + 1 := ⟨s - 1, by omega⟩
  exact ind t s0 p q hp hq hW

end PEqualNP.Outside.L_gct_174

theorem PEqualNP.Outside.L_gct_174 : ∀ (s t : ℕ) (p q : Polynomial ℝ), p.support.card = s → q.support.card ≤ t → 1 ≤ s → (p * Polynomial.derivative q - Polynomial.derivative p * q) ≠ 0 → (((p * Polynomial.derivative q - Polynomial.derivative p * q)).roots.toFinset.filter (fun x : ℝ => 0 < x)).card + s + 1 ≤ t + s ^ 2 :=
  PEqualNP.Outside.L_gct_174.main

import Mathlib
import PEqualNP.Defs

open Polynomial

namespace PEqualNP.Outside.L_gct_173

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

theorem main : ∀ (a : ℕ) (p q : Polynomial ℝ), (p * Polynomial.derivative q - Polynomial.derivative p * q) ≠ 0 → (Polynomial.C (a : ℝ) * p - Polynomial.X * Polynomial.derivative p) ≠ 0 → ((Polynomial.C (a : ℝ) * p - Polynomial.X * Polynomial.derivative p) * Polynomial.derivative (Polynomial.C (a : ℝ) * q - Polynomial.X * Polynomial.derivative q) - Polynomial.derivative (Polynomial.C (a : ℝ) * p - Polynomial.X * Polynomial.derivative p) * (Polynomial.C (a : ℝ) * q - Polynomial.X * Polynomial.derivative q)) ≠ 0 → (((p * Polynomial.derivative q - Polynomial.derivative p * q)).roots.toFinset.filter (fun x : ℝ => 0 < x)).card ≤ ((p).roots.toFinset.filter (fun x : ℝ => 0 < x)).card + (((Polynomial.C (a : ℝ) * p - Polynomial.X * Polynomial.derivative p)).roots.toFinset.filter (fun x : ℝ => 0 < x)).card + 1 + ((((Polynomial.C (a : ℝ) * p - Polynomial.X * Polynomial.derivative p) * Polynomial.derivative (Polynomial.C (a : ℝ) * q - Polynomial.X * Polynomial.derivative q) - Polynomial.derivative (Polynomial.C (a : ℝ) * p - Polynomial.X * Polynomial.derivative p) * (Polynomial.C (a : ℝ) * q - Polynomial.X * Polynomial.derivative q))).roots.toFinset.filter (fun x : ℝ => 0 < x)).card := by
  intro a p q hW hPa hG
  have hp : p ≠ 0 := by
    rintro rfl
    apply hW
    simp
  exact core _ p _ _ a hW hp hPa hG (id172 a p q)

end PEqualNP.Outside.L_gct_173

theorem PEqualNP.Outside.L_gct_173 : ∀ (a : ℕ) (p q : Polynomial ℝ), (p * Polynomial.derivative q - Polynomial.derivative p * q) ≠ 0 → (Polynomial.C (a : ℝ) * p - Polynomial.X * Polynomial.derivative p) ≠ 0 → ((Polynomial.C (a : ℝ) * p - Polynomial.X * Polynomial.derivative p) * Polynomial.derivative (Polynomial.C (a : ℝ) * q - Polynomial.X * Polynomial.derivative q) - Polynomial.derivative (Polynomial.C (a : ℝ) * p - Polynomial.X * Polynomial.derivative p) * (Polynomial.C (a : ℝ) * q - Polynomial.X * Polynomial.derivative q)) ≠ 0 → (((p * Polynomial.derivative q - Polynomial.derivative p * q)).roots.toFinset.filter (fun x : ℝ => 0 < x)).card ≤ ((p).roots.toFinset.filter (fun x : ℝ => 0 < x)).card + (((Polynomial.C (a : ℝ) * p - Polynomial.X * Polynomial.derivative p)).roots.toFinset.filter (fun x : ℝ => 0 < x)).card + 1 + ((((Polynomial.C (a : ℝ) * p - Polynomial.X * Polynomial.derivative p) * Polynomial.derivative (Polynomial.C (a : ℝ) * q - Polynomial.X * Polynomial.derivative q) - Polynomial.derivative (Polynomial.C (a : ℝ) * p - Polynomial.X * Polynomial.derivative p) * (Polynomial.C (a : ℝ) * q - Polynomial.X * Polynomial.derivative q))).roots.toFinset.filter (fun x : ℝ => 0 < x)).card :=
  PEqualNP.Outside.L_gct_173.main

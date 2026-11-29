import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_138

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

lemma key {ι : Type} [DecidableEq ι] : ∀ (n : ℕ) (T : Finset ι) (e c : ι → ℝ) (S : Finset ℝ),
    T.card = n → Set.InjOn e T → (∀ t ∈ T, c t ≠ 0) → T.Nonempty →
    (∀ x ∈ S, 0 < x ∧ ∑ t ∈ T, c t * x ^ (e t) = 0) → S.card + 1 ≤ n := by
  intro n
  induction n with
  | zero =>
    intro T e c S hn _ _ hne _
    rw [Finset.card_eq_zero] at hn
    subst hn
    exact absurd hne Finset.not_nonempty_empty
  | succ n ih =>
    intro T e c S hn hinj hc hne hS
    obtain ⟨t0, ht0⟩ := hne
    have hcard : (T.erase t0).card = n := by
      have h1 := Finset.card_erase_of_mem ht0
      omega
    have hf : ∀ x, 0 < x → HasDerivAt (fun x : ℝ => ∑ t ∈ T, c t * x ^ (e t - e t0))
        ((fun x : ℝ => ∑ t ∈ T.erase t0, (c t * (e t - e t0)) * x ^ (e t - e t0 - 1)) x) x := by
      intro x hx
      have h1 : HasDerivAt (fun x : ℝ => ∑ t ∈ T, c t * x ^ (e t - e t0))
          (∑ t ∈ T, c t * ((e t - e t0) * x ^ (e t - e t0 - 1))) x :=
        HasDerivAt.fun_sum (fun t _ =>
          (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul (c t))
      have h2 : ∑ t ∈ T, c t * ((e t - e t0) * x ^ (e t - e t0 - 1))
          = ∑ t ∈ T.erase t0, (c t * (e t - e t0)) * x ^ (e t - e t0 - 1) := by
        rw [← Finset.add_sum_erase T _ ht0]
        simp [mul_assoc]
      show HasDerivAt _ (∑ t ∈ T.erase t0, (c t * (e t - e t0)) * x ^ (e t - e t0 - 1)) x
      rw [← h2]
      exact h1
    have hz : ∀ x ∈ S, 0 < x ∧ (fun x : ℝ => ∑ t ∈ T, c t * x ^ (e t - e t0)) x = 0 := by
      intro x hx
      obtain ⟨hx0, hx1⟩ := hS x hx
      refine ⟨hx0, ?_⟩
      have h3 : ∑ t ∈ T, c t * x ^ (e t - e t0) = (∑ t ∈ T, c t * x ^ (e t)) / x ^ (e t0) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl (fun t _ => ?_)
        rw [Real.rpow_sub hx0, mul_div_assoc]
      show ∑ t ∈ T, c t * x ^ (e t - e t0) = 0
      rw [h3, hx1, zero_div]
    obtain ⟨S', hS', hcS⟩ := rolle_count _ _ hf S hz
    by_cases hE : (T.erase t0).Nonempty
    · have hinj' : Set.InjOn (fun t => e t - e t0 - 1) (T.erase t0) := by
        intro a ha b hb h
        have h' : e a - e t0 - 1 = e b - e t0 - 1 := h
        exact hinj (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase hb) (by linarith)
      have hnz : ∀ t ∈ T.erase t0, (fun t => c t * (e t - e t0)) t ≠ 0 := by
        intro t ht
        exact mul_ne_zero (hc t (Finset.mem_of_mem_erase ht))
          (sub_ne_zero.mpr (fun h => (Finset.ne_of_mem_erase ht)
            (hinj (Finset.mem_of_mem_erase ht) ht0 h)))
      have h5 := ih (T.erase t0) (fun t => e t - e t0 - 1) (fun t => c t * (e t - e t0)) S'
        hcard hinj' hnz hE (fun x hx => ⟨(hS' x hx).1, (hS' x hx).2.1⟩)
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hE
      have hSe : S = ∅ := by
        by_contra hne
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have h' : ∑ t ∈ T, c t * x ^ (e t - e t0) = 0 := (hz x hx).2
        rw [← Finset.add_sum_erase T _ ht0, hE] at h'
        simp at h'
        exact hc t0 ht0 h'
      subst hSe
      simp

lemma main (N : ℕ) (a c : Fin N → ℝ) (S : Finset ℝ) (ha : StrictMono a) (hc : ∃ i, c i ≠ 0)
    (hS : ∀ x ∈ S, 0 < x ∧ ∑ i, c i * x ^ (a i) = 0) : S.card + 1 ≤ N := by
  obtain ⟨i0, hi0⟩ := hc
  have hT : (Finset.univ.filter (fun i => c i ≠ 0)).Nonempty := ⟨i0, by simp [hi0]⟩
  have h := key _ (Finset.univ.filter (fun i => c i ≠ 0)) a c S rfl ha.injective.injOn
    (fun t ht => (Finset.mem_filter.mp ht).2) hT (fun x hx => ⟨(hS x hx).1, by
      rw [Finset.sum_filter_of_ne]
      · exact (hS x hx).2
      · intro t _ h
        exact left_ne_zero_of_mul h⟩)
  have h2 : (Finset.univ.filter (fun i => c i ≠ 0)).card ≤ N := by
    have h6 := Finset.card_filter_le (Finset.univ : Finset (Fin N)) (fun i => c i ≠ 0)
    simpa using h6
  omega

end PEqualNP.Outside.L_gct_138

theorem PEqualNP.Outside.L_gct_138 : ∀ (N : ℕ) (a c : Fin N → ℝ) (S : Finset ℝ), StrictMono a → (∃ i, c i ≠ 0) → (∀ x ∈ S, 0 < x ∧ ∑ i, c i * x ^ (a i) = 0) → S.card + 1 ≤ N :=
  fun N a c S ha hc hS => PEqualNP.Outside.L_gct_138.main N a c S ha hc hS

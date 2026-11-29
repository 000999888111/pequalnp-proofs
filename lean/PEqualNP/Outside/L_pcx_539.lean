import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_539

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Topology

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! Poincare inequality for random transpositions -/

def G (A : Finset V) : Finset (Equiv.Perm V) :=
  univ.filter (fun π => ∀ y, y ∉ A → π y = y)

lemma mem_G {A : Finset V} {π : Equiv.Perm V} : π ∈ G A ↔ ∀ y, y ∉ A → π y = y := by
  simp [G]

lemma one_mem_G (A : Finset V) : (1 : Equiv.Perm V) ∈ G A := by
  simp [mem_G]

lemma mul_mem_G {A : Finset V} {π ρ : Equiv.Perm V} (h1 : π ∈ G A) (h2 : ρ ∈ G A) :
    π * ρ ∈ G A := by
  rw [mem_G] at *
  intro y hy
  rw [Equiv.Perm.mul_apply, h2 y hy, h1 y hy]

lemma swap_mem_G {A : Finset V} {u v : V} (hu : u ∈ A) (hv : v ∈ A) :
    Equiv.swap u v ∈ G A := by
  rw [mem_G]
  intro y hy
  exact Equiv.swap_apply_of_ne_of_ne (fun h => hy (h ▸ hu)) (fun h => hy (h ▸ hv))

lemma G_mono {A B : Finset V} (h : A ⊆ B) : G A ⊆ G B := by
  intro π hπ
  rw [mem_G] at *
  exact fun y hy => hπ y (fun h' => hy (h h'))

lemma apply_mem_of_mem_G {A : Finset V} {π : Equiv.Perm V} (h : π ∈ G A) {k : V}
    (hk : k ∈ A) : π k ∈ A := by
  by_contra hc
  have h1 := mem_G.1 h _ hc
  have := π.injective h1
  rw [this] at hc
  exact hc hk

lemma class_sum {A : Finset V} {x k : V} (hx : x ∈ A) (hk : k ∈ A) (f : Equiv.Perm V → ℝ) :
    ∑ π ∈ (G A).filter (fun π => π k = x), f π =
      ∑ π ∈ G (A.erase x), f (π * Equiv.swap x k) := by
  refine Finset.sum_bij' (fun π _ => π * Equiv.swap x k) (fun π _ => π * Equiv.swap x k)
    ?_ ?_ ?_ ?_ ?_
  · intro π hπ
    rw [mem_filter] at hπ
    have h1 : π * Equiv.swap x k ∈ G A := mul_mem_G hπ.1 (swap_mem_G hx hk)
    rw [mem_G] at h1 ⊢
    intro y hy
    by_cases hyx : y = x
    · subst hyx
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
      exact hπ.2
    · exact h1 y (fun h => hy (mem_erase.2 ⟨hyx, h⟩))
  · intro π hπ
    have hπA : π ∈ G A := G_mono (erase_subset _ _) hπ
    rw [mem_filter]
    refine ⟨mul_mem_G hπA (swap_mem_G hx hk), ?_⟩
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
    exact mem_G.1 hπ x (by simp)
  · intro π _
    simp [mul_assoc]
  · intro π _
    simp [mul_assoc]
  · intro π _
    simp [mul_assoc]

lemma split_sum {A : Finset V} {x : V} (hx : x ∈ A) (f : Equiv.Perm V → ℝ) :
    ∑ π ∈ G A, f π = ∑ k ∈ A, ∑ π ∈ (G A).filter (fun π => π k = x), f π := by
  have h1 : ∀ π ∈ G A, f π = ∑ k ∈ A, if π k = x then f π else 0 := by
    intro π hπ
    have hk : π.symm x ∈ A := by
      by_contra hc
      have h2 := mem_G.1 hπ _ hc
      rw [Equiv.apply_symm_apply] at h2
      exact hc (h2 ▸ hx)
    rw [Finset.sum_eq_single (π.symm x)]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro h
      exact hb (by rw [← h]; simp)
    · exact fun h => absurd hk h
  rw [sum_congr rfl h1, sum_comm]
  exact sum_congr rfl fun k _ => (sum_filter _ _).symm

lemma sum_G_mul_right {A : Finset V} {c : Equiv.Perm V} (hc : c ∈ G A) (hc' : c⁻¹ ∈ G A)
    (f : Equiv.Perm V → ℝ) : ∑ π ∈ G A, f (π * c) = ∑ π ∈ G A, f π := by
  refine Finset.sum_bij' (fun π _ => π * c) (fun π _ => π * c⁻¹) ?_ ?_ ?_ ?_ ?_
  · exact fun π hπ => mul_mem_G hπ hc
  · exact fun π hπ => mul_mem_G hπ hc'
  · intro π _; simp
  · intro π _; simp
  · intro π _; rfl

lemma var_split {α : Type*} (S : Finset α) (f : α → ℝ) (g μ : ℝ)
    (hg : ∑ a ∈ S, f a = S.card * g) :
    ∑ a ∈ S, (f a - μ)^2 = ∑ a ∈ S, (f a - g)^2 + S.card * (g - μ)^2 := by
  have h : ∀ a ∈ S, (f a - μ)^2 = (f a - g)^2 + (2 * (g - μ) * f a + (μ^2 - g^2)) := by
    intro a _; ring
  rw [sum_congr rfl h, sum_add_distrib, sum_add_distrib, ← mul_sum, hg, sum_const,
    nsmul_eq_mul]
  ring

lemma pair_var {α : Type*} (S : Finset α) (g : α → ℝ) (μ : ℝ)
    (hg : ∑ a ∈ S, g a = S.card * μ) :
    ∑ k ∈ S, ∑ l ∈ S, (g k - g l)^2 = 2 * S.card * ∑ k ∈ S, (g k - μ)^2 := by
  have h1 : ∀ k ∈ S, ∑ l ∈ S, (g k - g l)^2 =
      S.card * (g k - μ)^2 + ∑ l ∈ S, (g l - μ)^2 := by
    intro k _
    have := var_split S g μ (g k) hg
    have e : ∑ l ∈ S, (g k - g l)^2 = ∑ l ∈ S, (g l - g k)^2 :=
      sum_congr rfl fun l _ => by ring
    rw [e, this]; ring
  rw [sum_congr rfl h1, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  ring

lemma poinc : ∀ (m : ℕ) (A : Finset V), A.card = m → ∀ (F : Equiv.Perm V → ℝ) (μ : ℝ),
    ∑ π ∈ G A, F π = (G A).card * μ →
    (m:ℝ) * ∑ π ∈ G A, (F π - μ)^2 ≤
      ∑ u ∈ A, ∑ v ∈ A, ∑ π ∈ G A, (F (π * Equiv.swap u v) - F π)^2 := by
  intro m
  induction m with
  | zero =>
    intro A _ F μ _
    rw [Nat.cast_zero, zero_mul]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  | succ m ih =>
    intro A hA F μ hμ
    set Q := ∑ u ∈ A, ∑ v ∈ A, ∑ π ∈ G A, (F (π * Equiv.swap u v) - F π)^2 with hQ
    have hQ0 : 0 ≤ Q :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    set D := ∑ π ∈ G A, (F π - μ)^2 with hD
    let B : V → ℝ := fun x => ∑ k ∈ A, ∑ l ∈ A,
      ∑ π ∈ (G A).filter (fun π => π k = x), (F (π * Equiv.swap k l) - F π)^2
    let E : V → ℝ := fun x => ∑ k ∈ A, ∑ u ∈ A.erase k, ∑ v ∈ A.erase k,
      ∑ π ∈ (G A).filter (fun π => π k = x), (F (π * Equiv.swap u v) - F π)^2
    have hBsum : ∑ x ∈ A, B x = Q := by
      simp only [B]
      rw [sum_comm, hQ]
      refine sum_congr rfl fun k hk => ?_
      rw [sum_comm]
      refine sum_congr rfl fun l _ => ?_
      rw [sum_comm' (t' := G A) (s' := fun π => {π k})]
      · simp
      · intro x π
        simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨_, h2, h3⟩
          exact ⟨h3.symm, h2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨h1 ▸ apply_mem_of_mem_G h2 hk, h2, h1.symm⟩
    have hEsum : ∑ x ∈ A, E x = ∑ k ∈ A, ∑ u ∈ A.erase k, ∑ v ∈ A.erase k,
        ∑ π ∈ G A, (F (π * Equiv.swap u v) - F π)^2 := by
      simp only [E]
      rw [sum_comm]
      refine sum_congr rfl fun k hk => ?_
      rw [sum_comm]
      refine sum_congr rfl fun u _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun v _ => ?_
      rw [sum_comm' (t' := G A) (s' := fun π => {π k})]
      · simp
      · intro x π
        simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨_, h2, h3⟩
          exact ⟨h3.symm, h2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨h1 ▸ apply_mem_of_mem_G h2 hk, h2, h1.symm⟩
    have hEle : ∑ x ∈ A, E x ≤ ((m:ℝ) - 1) * Q + 0 := by
      rw [hEsum, add_zero]
      let q : V → V → ℝ := fun u v => ∑ π ∈ G A, (F (π * Equiv.swap u v) - F π)^2
      have hqd : ∀ u, q u u = 0 := by
        intro u
        simp [q, Equiv.swap_self, ← Equiv.Perm.one_def]
      have hq0 : ∀ u v, 0 ≤ q u v := fun u v => sum_nonneg fun _ _ => sq_nonneg _
      change ∑ k ∈ A, ∑ u ∈ A.erase k, ∑ v ∈ A.erase k, q u v ≤ ((m:ℝ) - 1) * Q
      have h1 : ∀ k ∈ A, ∑ u ∈ A.erase k, ∑ v ∈ A.erase k, q u v =
          ∑ u ∈ A, ∑ v ∈ A, if u ≠ k ∧ v ≠ k then q u v else 0 := by
        intro k _
        rw [← filter_ne' A k, sum_filter]
        refine sum_congr rfl fun u _ => ?_
        by_cases h : u ≠ k
        · rw [if_pos h, sum_filter]
          exact sum_congr rfl fun v _ => by simp [h]
        · rw [if_neg h]
          exact (sum_eq_zero fun v _ => by simp [h]).symm
      rw [sum_congr rfl h1, sum_comm]
      have hQq : Q = ∑ u ∈ A, ∑ v ∈ A, q u v := rfl
      rw [hQq, mul_sum]
      refine sum_le_sum fun u hu => ?_
      rw [sum_comm, mul_sum]
      refine sum_le_sum fun v hv => ?_
      by_cases huv : u = v
      · subst huv
        rw [hqd]
        simp
      · rw [← sum_filter, sum_const, nsmul_eq_mul]
        have hset : A.filter (fun k => u ≠ k ∧ v ≠ k) = (A.erase u).erase v := by
          ext k
          simp only [mem_filter, mem_erase]
          constructor
          · rintro ⟨h1, h2, h3⟩; exact ⟨h3.symm, h2.symm, h1⟩
          · rintro ⟨h1, h2, h3⟩; exact ⟨h3, h2.symm, h1.symm⟩
        have hv' : v ∈ A.erase u := mem_erase.2 ⟨Ne.symm huv, hv⟩
        have hc : ((A.erase u).erase v).card + 1 = m := by
          rw [card_erase_add_one hv', card_erase_of_mem hu, hA]
          omega
        have hc' : (((A.erase u).erase v).card : ℝ) = (m:ℝ) - 1 := by
          have : (((A.erase u).erase v).card : ℝ) + 1 = m := by exact_mod_cast hc
          linarith
        rw [hset, hc']
    have hmain : ∀ x ∈ A, (m:ℝ) * D ≤ E x + (m:ℝ) * (B x / (2 * ((m:ℝ)+1))) := by
      intro x hx
      set A' := A.erase x with hA'
      have hcA' : A'.card = m := by
        rw [hA', card_erase_of_mem hx, hA]; omega
      set M := (G A').card with hM
      have hMpos : (0:ℝ) < M := by
        exact_mod_cast card_pos.2 ⟨1, one_mem_G A'⟩
      let g : V → ℝ := fun k => (∑ π ∈ G A', F (π * Equiv.swap x k)) / M
      have hg : ∀ k, ∑ π ∈ G A', F (π * Equiv.swap x k) = (M:ℝ) * g k := by
        intro k
        simp only [g]
        field_simp
      have hcard : ((G A).card : ℝ) = (A.card : ℝ) * M := by
        have := split_sum hx (fun _ : Equiv.Perm V => (1:ℝ))
        rw [sum_const, nsmul_eq_mul, mul_one] at this
        have h2 : ∀ k ∈ A, ∑ π ∈ (G A).filter (fun π => π k = x), (1:ℝ) = M := by
          intro k hk
          rw [class_sum hx hk]
          simp [hM, hA']
        rw [this, sum_congr rfl h2, sum_const, nsmul_eq_mul]
      have hgμ : ∑ k ∈ A, g k = (A.card : ℝ) * μ := by
        have h1 := split_sum hx F
        rw [hμ] at h1
        have h2 : ∀ k ∈ A, ∑ π ∈ (G A).filter (fun π => π k = x), F π = (M:ℝ) * g k := by
          intro k hk
          rw [class_sum hx hk, ← hA', hg]
        rw [sum_congr rfl h2, ← mul_sum, hcard] at h1
        have : (M:ℝ) * ((A.card : ℝ) * μ - ∑ k ∈ A, g k) = 0 := by linear_combination h1
        rcases mul_eq_zero.1 this with h | h
        · exact absurd h hMpos.ne'
        · linarith
      have hDsplit : D = ∑ k ∈ A, ∑ π ∈ G A', (F (π * Equiv.swap x k) - g k)^2
          + (M:ℝ) * ∑ k ∈ A, (g k - μ)^2 := by
        rw [hD, split_sum hx, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun k hk => ?_
        rw [class_sum hx hk, ← hA']
        exact var_split (G A') (fun π => F (π * Equiv.swap x k)) (g k) μ (hg k)
      have hwithin : (m:ℝ) * ∑ k ∈ A, ∑ π ∈ G A', (F (π * Equiv.swap x k) - g k)^2 ≤ E x := by
        rw [mul_sum]
        simp only [E]
        refine sum_le_sum fun k hk => ?_
        refine le_trans (ih A' hcA' (fun π => F (π * Equiv.swap x k)) (g k) (hg k)) (le_of_eq ?_)
        have hmem : ∀ u, u ∈ A' ↔ Equiv.swap x k u ∈ A.erase k := by
          intro u
          rw [hA', mem_erase, mem_erase]
          by_cases h1 : u = x
          · subst h1
            simp
          · by_cases h2 : u = k
            · subst h2
              rw [Equiv.swap_apply_right]
              exact ⟨fun _ => ⟨Ne.symm h1, hx⟩, fun _ => ⟨h1, hk⟩⟩
            · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
              exact ⟨fun h => ⟨h2, h.2⟩, fun h => ⟨h1, h.2⟩⟩
        refine sum_equiv (Equiv.swap x k) hmem fun u _ => ?_
        refine sum_equiv (Equiv.swap x k) hmem fun v _ => ?_
        rw [class_sum hx hk, ← hA']
        refine sum_congr rfl fun π _ => ?_
        rw [mul_assoc, mul_assoc, Equiv.mul_swap_eq_swap_mul (Equiv.swap x k)]
        simp only [Equiv.swap_apply_self]
      have hbetween : (M:ℝ) * ∑ k ∈ A, (g k - μ)^2 ≤ B x / (2 * ((m:ℝ)+1)) := by
        have hpv := pair_var A g μ hgμ
        have hAc : (A.card : ℝ) = (m:ℝ) + 1 := by rw [hA]; push_cast; ring
        rw [hAc] at hpv
        have hle : (M:ℝ) * ∑ k ∈ A, ∑ l ∈ A, (g k - g l)^2 ≤ B x := by
          rw [mul_sum]
          simp only [B]
          refine sum_le_sum fun k hk => ?_
          rw [mul_sum]
          refine sum_le_sum fun l hl => ?_
          rw [class_sum hx hk, ← hA']
          set c := Equiv.swap x k * Equiv.swap k l * Equiv.swap x l with hc
          have hcm : c ∈ G A' := by
            rw [mem_G]
            intro y hy
            by_cases hyx : y = x
            · subst hyx
              simp only [hc, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
              by_cases h1 : l = k
              · subst h1; simp
              by_cases h2 : l = y
              · subst h2; simp
              rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
            · have hyA : y ∉ A := fun h => hy (mem_erase.2 ⟨hyx, h⟩)
              have hyk : y ≠ k := fun h => hyA (h ▸ hk)
              have hyl : y ≠ l := fun h => hyA (h ▸ hl)
              simp only [hc, Equiv.Perm.mul_apply]
              rw [Equiv.swap_apply_of_ne_of_ne hyx hyl, Equiv.swap_apply_of_ne_of_ne hyk hyl,
                Equiv.swap_apply_of_ne_of_ne hyx hyk]
          have hcm' : c⁻¹ ∈ G A' := by
            rw [mem_G]
            intro y hy
            rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]
            exact (mem_G.1 hcm y hy).symm
          have hgl : (M:ℝ) * g l =
              ∑ π ∈ G A', F (π * Equiv.swap x k * Equiv.swap k l) := by
            rw [← hg l, ← sum_G_mul_right hcm hcm' (fun π => F (π * Equiv.swap x l))]
            refine sum_congr rfl fun π _ => ?_
            have : π * c * Equiv.swap x l = π * Equiv.swap x k * Equiv.swap k l := by
              simp only [hc, mul_assoc, Equiv.swap_mul_self, mul_one]
            rw [this]
          have hdiff : ∑ π ∈ G A', (F (π * Equiv.swap x k * Equiv.swap k l)
              - F (π * Equiv.swap x k)) = (M:ℝ) * (g l - g k) := by
            rw [sum_sub_distrib, ← hgl, hg k]; ring
          have hcs := sq_sum_le_card_mul_sum_sq (s := G A')
            (f := fun π => F (π * Equiv.swap x k * Equiv.swap k l) - F (π * Equiv.swap x k))
          rw [hdiff, ← hM] at hcs
          have : (M:ℝ) * ((M:ℝ) * (g k - g l)^2) ≤ (M:ℝ) *
              ∑ π ∈ G A', (F (π * Equiv.swap x k * Equiv.swap k l)
                - F (π * Equiv.swap x k))^2 := by
            refine le_trans (le_of_eq ?_) hcs
            ring
          exact le_of_mul_le_mul_left this hMpos
        rw [hpv] at hle
        rw [le_div_iff₀ (by positivity)]
        linarith
      rw [hDsplit, mul_add]
      exact add_le_add hwithin (mul_le_mul_of_nonneg_left hbetween (Nat.cast_nonneg _))
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · subst hm0
      obtain ⟨a, ha⟩ := card_eq_one.1 hA
      have hG : G A = {1} := by
        refine eq_singleton_iff_unique_mem.2 ⟨one_mem_G A, fun π hπ => ?_⟩
        ext y
        rw [Equiv.Perm.one_apply]
        by_cases hy : y ∈ A
        · have h2 := apply_mem_of_mem_G hπ hy
          rw [ha, mem_singleton] at h2 hy
          rw [h2, hy]
        · exact mem_G.1 hπ y hy
      have : D = 0 := by
        rw [hG] at hμ
        simp only [sum_singleton, card_singleton, Nat.cast_one, one_mul] at hμ
        rw [hD, hG, sum_singleton, hμ]
        ring
      rw [this, mul_zero]
      exact hQ0
    · have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hmpos
      have h1 := sum_le_sum hmain
      rw [sum_const, nsmul_eq_mul, sum_add_distrib, ← mul_sum, ← sum_div, hBsum, hA] at h1
      have h2 : (m:ℝ) * (Q / (2 * ((m:ℝ)+1))) ≤ Q := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith
      have h3 : (m:ℝ) * (((m+1 : ℕ) : ℝ) * D) ≤ (m:ℝ) * Q := by
        have e : (m:ℝ) * (((m+1 : ℕ) : ℝ) * D) = ((m+1 : ℕ) : ℝ) * ((m:ℝ) * D) := by ring
        rw [e]
        linarith
      exact le_of_mul_le_mul_left h3 (by linarith)

lemma poinc_univ (F : Equiv.Perm V → ℝ) (μ : ℝ)
    (hμ : ∑ π, F π = Fintype.card (Equiv.Perm V) * μ) :
    (Fintype.card V : ℝ) * ∑ π, (F π - μ)^2 ≤
      ∑ π : Equiv.Perm V, ∑ u, ∑ v, (F (π * Equiv.swap u v) - F π)^2 := by
  have hG : G (univ : Finset V) = univ := by
    ext π; simp [mem_G]
  have := poinc (Fintype.card V) (univ : Finset V) card_univ F μ (by rw [hG, card_univ]; exact hμ)
  rw [hG] at this
  refine le_trans this (le_of_eq ?_)
  rw [sum_comm (s := (univ : Finset (Equiv.Perm V)))]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm (s := (univ : Finset (Equiv.Perm V)))]

/-! Averages over permutations -/

lemma sum_mulr (u v : V) (f : Equiv.Perm V → ℝ) :
    ∑ π : Equiv.Perm V, f (π * Equiv.swap u v) = ∑ π, f π :=
  Equiv.sum_comp (Equiv.mulRight (Equiv.swap u v)) f

lemma avg1 (i : V) (g : V → ℝ) :
    (Fintype.card V : ℝ) * ∑ π : Equiv.Perm V, g (π i)
      = Fintype.card (Equiv.Perm V) * ∑ p, g p := by
  have h1 : ∀ i', ∑ π : Equiv.Perm V, g (π i') = ∑ π : Equiv.Perm V, g (π i) := by
    intro i'
    rw [← sum_mulr i i' (fun π => g (π i))]
    simp
  have h2 : ∑ i' : V, ∑ π : Equiv.Perm V, g (π i')
      = Fintype.card (Equiv.Perm V) * ∑ p, g p := by
    rw [sum_comm]
    rw [sum_congr rfl (fun (π : Equiv.Perm V) _ => Equiv.sum_comp π g), sum_const, card_univ,
      nsmul_eq_mul]
  rw [sum_congr rfl (fun i' _ => h1 i'), sum_const, card_univ, nsmul_eq_mul] at h2
  exact h2

lemma avg2 (i j : V) (hij : j ≠ i) (g : V → V → ℝ) :
    ((Fintype.card V : ℝ) - 1) * (Fintype.card V : ℝ) * ∑ π : Equiv.Perm V, g (π i) (π j)
      = Fintype.card (Equiv.Perm V) * ∑ p, (∑ q, g p q - g p p) := by
  have h1 : ∀ j' ∈ univ.erase i, ∑ π : Equiv.Perm V, g (π i) (π j')
      = ∑ π : Equiv.Perm V, g (π i) (π j) := by
    intro j' hj'
    have hj'i : j' ≠ i := ne_of_mem_erase hj'
    rw [← sum_mulr j j' (fun π => g (π i) (π j))]
    refine sum_congr rfl fun π _ => ?_
    simp [Equiv.swap_apply_of_ne_of_ne hij.symm hj'i.symm]
  have h2 : ∑ j' ∈ univ.erase i, ∑ π : Equiv.Perm V, g (π i) (π j')
      = ∑ π : Equiv.Perm V, (∑ q, g (π i) q - g (π i) (π i)) := by
    rw [sum_comm]
    refine sum_congr rfl fun π _ => ?_
    rw [sum_erase_eq_sub (mem_univ i), Equiv.sum_comp π (fun q => g (π i) q)]
  rw [sum_congr rfl h1, sum_const, card_erase_of_mem (mem_univ _), card_univ,
    nsmul_eq_mul] at h2
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨i⟩
  rw [Nat.cast_sub hpos, Nat.cast_one] at h2
  rw [← avg1 i (fun p => ∑ q, g p q - g p p), ← h2]
  ring

/-! The statistic and the Stein pair -/

variable (a : V → V → ℝ)

def Y (σ : Equiv.Perm V) : ℝ := ∑ i, a i (σ i)

def Dl (σ : Equiv.Perm V) (u v : V) : ℝ := Y a (σ * Equiv.swap u v) - Y a σ

def Aq : ℝ := ∑ i, ∑ p, (a i p)^2

def Rr (σ : Equiv.Perm V) : ℝ := ∑ i, ∑ j, a i (σ j) * a j (σ i)

def Sq (σ : Equiv.Perm V) : ℝ := (Fintype.card V : ℝ) * ∑ i, (a i (σ i))^2

def T0 (σ : Equiv.Perm V) : ℝ := Sq a σ + Rr a σ

lemma sum_two_point {u v : V} (huv : u ≠ v) (f g : V → ℝ)
    (h : ∀ i, i ≠ u → i ≠ v → f i = g i) :
    ∑ i, f i - ∑ i, g i = (f u - g u) + (f v - g v) := by
  rw [← sum_sub_distrib]
  rw [← sum_subset (subset_univ {u, v})]
  · rw [sum_pair huv]
  · intro i _ hi
    simp only [mem_insert, mem_singleton, not_or] at hi
    rw [h i hi.1 hi.2, sub_self]

lemma Dl_eq (σ : Equiv.Perm V) (u v : V) :
    Dl a σ u v = a u (σ v) + a v (σ u) - a u (σ u) - a v (σ v) := by
  unfold Dl Y
  by_cases huv : u = v
  · subst huv
    simp [← Equiv.Perm.one_def]
  · rw [sum_two_point huv]
    · simp; ring
    · intro i h1 h2
      simp [Equiv.swap_apply_of_ne_of_ne h1 h2]

lemma Sq_diff (σ : Equiv.Perm V) (u v : V) :
    Sq a (σ * Equiv.swap u v) - Sq a σ = (Fintype.card V : ℝ) *
      ((a u (σ v))^2 + (a v (σ u))^2 - (a u (σ u))^2 - (a v (σ v))^2) := by
  have := Dl_eq (fun i p => (a i p)^2) σ u v
  unfold Dl Y at this
  unfold Sq
  rw [← mul_sub, this]

lemma Dl_symm_arg (σ : Equiv.Perm V) (u v : V) :
    Dl a (σ * Equiv.swap u v) u v = - Dl a σ u v := by
  unfold Dl
  rw [mul_assoc, Equiv.swap_mul_self, mul_one]; ring

lemma sum_Dl (hr : ∀ i, ∑ p, a i p = 0) (σ : Equiv.Perm V) :
    ∑ u, ∑ v, Dl a σ u v = -2 * (Fintype.card V : ℝ) * Y a σ := by
  simp only [Dl_eq, sum_sub_distrib, sum_add_distrib]
  have h1 : ∑ u, ∑ v, a u (σ v) = 0 := by
    refine sum_eq_zero fun u _ => ?_
    rw [Equiv.sum_comp σ (fun p => a u p), hr]
  have h2 : ∑ u : V, ∑ v, a v (σ u) = 0 := by rw [sum_comm]; exact h1
  rw [h1, h2]
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum, Y]
  ring

lemma sum_Dl_sq (hr : ∀ i, ∑ p, a i p = 0) (hc : ∀ p, ∑ i, a i p = 0) (σ : Equiv.Perm V) :
    ∑ u, ∑ v, (Dl a σ u v)^2 = 2 * (T0 a σ + Aq a + (Y a σ)^2) := by
  have e : ∀ u v, (Dl a σ u v)^2 =
      (a u (σ v))^2 + (a v (σ u))^2 + (a u (σ u))^2 + (a v (σ v))^2
      + 2 * (a u (σ v) * a v (σ u)) - 2 * (a u (σ u) * a u (σ v))
      - 2 * (a v (σ v) * a u (σ v)) - 2 * (a u (σ u) * a v (σ u))
      - 2 * (a v (σ v) * a v (σ u)) + 2 * (a u (σ u) * a v (σ v)) := by
    intro u v; rw [Dl_eq]; ring
  simp only [e, sum_sub_distrib, sum_add_distrib]
  have A1 : ∑ u, ∑ v, (a u (σ v))^2 = Aq a :=
    sum_congr rfl fun u _ => Equiv.sum_comp σ (fun p => (a u p)^2)
  have A2 : ∑ u : V, ∑ v, (a v (σ u))^2 = Aq a := by rw [sum_comm]; exact A1
  have D1 : ∑ u : V, ∑ v : V, (a u (σ u))^2 = (Fintype.card V : ℝ) * ∑ i, (a i (σ i))^2 := by
    simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  have D2 : ∑ u : V, ∑ v : V, (a v (σ v))^2 = (Fintype.card V : ℝ) * ∑ i, (a i (σ i))^2 := by
    simp only [sum_const, card_univ, nsmul_eq_mul]
  have RR : ∑ u, ∑ v, 2 * (a u (σ v) * a v (σ u)) = 2 * Rr a σ := by
    simp only [Rr, mul_sum]
  have Z1 : ∑ u, ∑ v, 2 * (a u (σ u) * a u (σ v)) = 0 := by
    refine sum_eq_zero fun u _ => ?_
    rw [← mul_sum, ← mul_sum, Equiv.sum_comp σ (fun p => a u p), hr]; ring
  have Z2 : ∑ u, ∑ v, 2 * (a v (σ v) * a u (σ v)) = 0 := by
    rw [sum_comm]
    refine sum_eq_zero fun v _ => ?_
    rw [← mul_sum, ← mul_sum, hc]; ring
  have Z3 : ∑ u, ∑ v, 2 * (a u (σ u) * a v (σ u)) = 0 := by
    refine sum_eq_zero fun u _ => ?_
    rw [← mul_sum, ← mul_sum, hc]; ring
  have Z4 : ∑ u, ∑ v, 2 * (a v (σ v) * a v (σ u)) = 0 := by
    rw [sum_comm]
    refine sum_eq_zero fun v _ => ?_
    rw [← mul_sum, ← mul_sum, Equiv.sum_comp σ (fun p => a v p), hr]; ring
  have YY : ∑ u, ∑ v, 2 * (a u (σ u) * a v (σ v)) = 2 * (Y a σ)^2 := by
    rw [sq, Y, sum_mul_sum, mul_sum]
    simp only [mul_sum]
  rw [A1, A2, D1, D2, RR, Z1, Z2, Z3, Z4, YY]
  unfold T0 Sq
  ring

lemma stein_id (hr : ∀ i, ∑ p, a i p = 0) (f : ℝ → ℂ) :
    4 * (Fintype.card V : ℂ) * ∑ σ, (Y a σ : ℂ) * f (Y a σ)
      = ∑ σ, ∑ u, ∑ v, (Dl a σ u v : ℂ) *
          (f (Y a (σ * Equiv.swap u v)) - f (Y a σ)) := by
  set S1 := ∑ σ, ∑ u, ∑ v, (Dl a σ u v : ℂ) * f (Y a σ) with hS1
  set S2 := ∑ σ, ∑ u, ∑ v, (Dl a σ u v : ℂ) * f (Y a (σ * Equiv.swap u v)) with hS2
  have hanti : S2 = - S1 := by
    have swap3 : ∀ g : Equiv.Perm V → V → V → ℂ,
        ∑ σ, ∑ u, ∑ v, g σ u v = ∑ u, ∑ v, ∑ σ, g σ u v := by
      intro g
      rw [sum_comm]
      exact sum_congr rfl fun u _ => sum_comm
    rw [hS1, hS2, swap3, swap3, ← sum_neg_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [← sum_neg_distrib]
    rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap u v))
      (fun σ => (Dl a σ u v : ℂ) * f (Y a (σ * Equiv.swap u v)))]
    refine sum_congr rfl fun σ _ => ?_
    simp only [Equiv.coe_mulRight]
    rw [Dl_symm_arg, mul_assoc, Equiv.swap_mul_self, mul_one]
    push_cast; ring
  have hS1' : S1 = -2 * (Fintype.card V : ℂ) * ∑ σ, (Y a σ : ℂ) * f (Y a σ) := by
    rw [hS1, mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    simp only [← sum_mul]
    have := congrArg (fun x : ℝ => (x : ℂ)) (sum_Dl a hr σ)
    push_cast at this
    rw [this]; ring
  have : ∑ σ, ∑ u, ∑ v, (Dl a σ u v : ℂ) *
      (f (Y a (σ * Equiv.swap u v)) - f (Y a σ)) = S2 - S1 := by
    simp only [mul_sub, sum_sub_distrib, hS1, hS2]
  rw [this, hanti, hS1']
  ring

lemma second_moment (hr : ∀ i, ∑ p, a i p = 0) (hc : ∀ p, ∑ i, a i p = 0)
    (hn : 2 ≤ Fintype.card V) :
    ((Fintype.card V : ℝ) - 1) * ∑ σ, (Y a σ)^2
      = Fintype.card (Equiv.Perm V) * Aq a := by
  set n := (Fintype.card V : ℝ) with hndef
  set N := (Fintype.card (Equiv.Perm V) : ℝ) with hN
  have hnR : (2:ℝ) ≤ n := by rw [hndef]; exact_mod_cast hn
  have h0 : ∑ σ, (Y a σ)^2 = ∑ i, ∑ j, ∑ σ : Equiv.Perm V, a i (σ i) * a j (σ j) := by
    have : ∀ σ, (Y a σ)^2 = ∑ i, ∑ j, a i (σ i) * a j (σ j) := by
      intro σ; rw [sq, Y, sum_mul_sum]
    rw [sum_congr rfl fun σ _ => this σ, sum_comm]
    exact sum_congr rfl fun i _ => sum_comm
  have hij : ∀ i j, (n - 1) * n * ∑ σ : Equiv.Perm V, a i (σ i) * a j (σ j)
      = N * (if j = i then (n - 1) * ∑ p, (a i p)^2 else - ∑ p, a i p * a j p) := by
    intro i j
    split_ifs with h
    · subst h
      have := avg1 j (fun p => (a j p)^2)
      rw [← hndef, ← hN] at this
      have e : ∑ σ : Equiv.Perm V, a j (σ j) * a j (σ j)
          = ∑ σ : Equiv.Perm V, (a j (σ j))^2 := sum_congr rfl fun σ _ => (sq _).symm
      rw [e]
      linear_combination (n - 1) * this
    · have := avg2 i j h (fun p q => a i p * a j q)
      rw [← hndef, ← hN] at this
      rw [this]
      congr 1
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun p _ => ?_
      rw [← mul_sum, hr, mul_zero, zero_sub]
  have h1 : (n - 1) * n * ∑ σ, (Y a σ)^2 = N * (n * Aq a) := by
    rw [h0, mul_sum]
    have hi : ∀ i, (n - 1) * n * ∑ j, ∑ σ : Equiv.Perm V, a i (σ i) * a j (σ j)
        = N * ((n - 1) * ∑ p, (a i p)^2 + ∑ p, (a i p)^2
            - ∑ j, ∑ p, a i p * a j p) := by
      intro i
      rw [mul_sum, sum_congr rfl fun j _ => hij i j, ← mul_sum]
      congr 1
      have e : ∀ j, (if j = i then (n - 1) * ∑ p, (a i p)^2 else - ∑ p, a i p * a j p)
          = (if j = i then (n - 1) * ∑ p, (a i p)^2 + ∑ p, (a i p)^2 else 0)
            - ∑ p, a i p * a j p := by
        intro j
        split_ifs with h
        · subst h
          have : ∑ p, a j p * a j p = ∑ p, (a j p)^2 := sum_congr rfl fun p _ => (sq _).symm
          rw [this]; ring
        · ring
      rw [sum_congr rfl fun j _ => e j, sum_sub_distrib, sum_ite_eq' univ i]
      simp
    rw [sum_congr rfl fun i _ => hi i, ← mul_sum]
    congr 1
    have z : ∑ i, ∑ j, ∑ p, a i p * a j p = 0 := by
      refine sum_eq_zero fun i _ => ?_
      rw [sum_comm]
      refine sum_eq_zero fun p _ => ?_
      rw [← mul_sum, hc, mul_zero]
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, z]
    unfold Aq
    ring
  have : n * ((n - 1) * ∑ σ, (Y a σ)^2) = n * (N * Aq a) := by
    linear_combination h1
  exact mul_left_cancel₀ (by linarith : n ≠ 0) this

lemma row_le (h2 : ∀ i p, |a i p| ≤ 2) (i p : V) : (a i p)^2 ≤ 4 := by
  have := abs_le.1 (h2 i p)
  nlinarith [this.1, this.2]

lemma Rr_diff_sq (σ : Equiv.Perm V) (u v : V) :
    (Rr a (σ * Equiv.swap u v) - Rr a σ)^2 ≤
      16 * ((∑ p, (a u p)^2)^2 + (∑ p, (a v p)^2)^2
        + (∑ j, (a j (σ u))^2)^2 + (∑ j, (a j (σ v))^2)^2) := by
  set row : V → ℝ := fun i => ∑ p, (a i p)^2 with hrow
  set col : V → ℝ := fun p => ∑ j, (a j p)^2 with hcol
  let t : Equiv.Perm V → V → V → ℝ := fun τ i j =>
    ((a i (τ j))^2 + (a j (τ i))^2) / 2
  have ht0 : ∀ τ i j, 0 ≤ t τ i j := fun τ i j => by positivity
  have habs : ∀ τ : Equiv.Perm V, ∀ i j, |a i (τ j) * a j (τ i)| ≤ t τ i j := by
    intro τ i j
    rw [abs_le]
    simp only [t]
    constructor
    · nlinarith [sq_nonneg (a i (τ j) + a j (τ i))]
    · nlinarith [sq_nonneg (a i (τ j) - a j (τ i))]
  let χ : V → ℝ := fun i => (if i = u then 1 else 0) + (if i = v then 1 else 0)
  have hχ0 : ∀ i, 0 ≤ χ i := by
    intro i; simp only [χ]; split_ifs <;> norm_num
  have hrowsum : ∀ τ : Equiv.Perm V, ∀ i, ∑ j, t τ i j = (row i + col (τ i)) / 2 := by
    intro τ i
    simp only [t]
    rw [← sum_div, sum_add_distrib, Equiv.sum_comp τ (fun p => (a i p)^2)]
  have hχsum : ∀ g : V → ℝ, ∑ i, χ i * g i = g u + g v := by
    intro g
    simp only [χ, add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq',
      mem_univ, if_true]
  have htot : ∀ τ : Equiv.Perm V, ∑ i, ∑ j, (χ i + χ j) * t τ i j
      = row u + row v + col (τ u) + col (τ v) := by
    intro τ
    simp only [add_mul, sum_add_distrib]
    have e1 : ∑ i, ∑ j, χ i * t τ i j = ∑ i, χ i * ((row i + col (τ i)) / 2) :=
      sum_congr rfl fun i _ => by rw [← mul_sum, hrowsum]
    have e2 : ∑ i, ∑ j, χ j * t τ i j = ∑ i, ∑ j, χ i * t τ i j := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      simp only [t]
      ring
    rw [e2, e1, hχsum]
    ring
  have hterm : ∀ i j, |a i ((σ * Equiv.swap u v) j) * a j ((σ * Equiv.swap u v) i)
      - a i (σ j) * a j (σ i)|
      ≤ (χ i + χ j) * t (σ * Equiv.swap u v) i j + (χ i + χ j) * t σ i j := by
    intro i j
    by_cases h : (i = u ∨ i = v) ∨ (j = u ∨ j = v)
    · have h1 : 1 ≤ χ i + χ j := by
        have key : ∀ k, (k = u ∨ k = v) → 1 ≤ χ k := by
          intro k hk
          simp only [χ]
          rcases hk with hk | hk
          · rw [if_pos hk]; split_ifs <;> norm_num
          · rw [if_pos hk]; split_ifs <;> norm_num
        rcases h with h | h
        · linarith [key i h, hχ0 j]
        · linarith [key j h, hχ0 i]
      refine le_trans (abs_sub _ _) (add_le_add ?_ ?_)
      · refine le_trans (habs (σ * Equiv.swap u v) i j) ?_
        exact le_mul_of_one_le_left (ht0 _ _ _) h1
      · exact le_trans (habs σ i j) (le_mul_of_one_le_left (ht0 _ _ _) h1)
    · simp only [not_or] at h
      have hi : (σ * Equiv.swap u v) i = σ i := by
        simp [Equiv.swap_apply_of_ne_of_ne h.1.1 h.1.2]
      have hj : (σ * Equiv.swap u v) j = σ j := by
        simp [Equiv.swap_apply_of_ne_of_ne h.2.1 h.2.2]
      rw [hi, hj, sub_self, abs_zero]
      exact add_nonneg (mul_nonneg (add_nonneg (hχ0 _) (hχ0 _)) (ht0 _ _ _))
        (mul_nonneg (add_nonneg (hχ0 _) (hχ0 _)) (ht0 _ _ _))
  have hb : |Rr a (σ * Equiv.swap u v) - Rr a σ| ≤
      2 * (row u + row v + col (σ u) + col (σ v)) := by
    unfold Rr
    rw [← sum_sub_distrib]
    simp only [← sum_sub_distrib]
    refine le_trans (abs_sum_le_sum_abs _ _) ?_
    refine le_trans (sum_le_sum fun i _ => abs_sum_le_sum_abs _ _) ?_
    refine le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ => hterm i j) ?_
    simp only [sum_add_distrib (f := fun j => (χ _ + χ j) * t (σ * Equiv.swap u v) _ j)]
    rw [sum_add_distrib, htot, htot]
    have hu : (σ * Equiv.swap u v) u = σ v := by simp
    have hv : (σ * Equiv.swap u v) v = σ u := by simp
    rw [hu, hv]
    linarith
  have h4 := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs] at h4
  refine le_trans h4 ?_
  change (2 * (row u + row v + col (σ u) + col (σ v)))^2 ≤
    16 * ((row u)^2 + (row v)^2 + (col (σ u))^2 + (col (σ v))^2)
  nlinarith [sq_nonneg (row u - row v), sq_nonneg (row u - col (σ u)),
    sq_nonneg (row u - col (σ v)), sq_nonneg (row v - col (σ u)),
    sq_nonneg (row v - col (σ v)), sq_nonneg (col (σ u) - col (σ v))]

lemma sum_sq_le_of (h2 : ∀ i p, |a i p| ≤ 2) (r : V → ℝ)
    (hr0 : ∀ i, 0 ≤ r i) (hr4 : ∀ i, r i ≤ 4 * (Fintype.card V : ℝ)) (hrs : ∑ i, r i = Aq a) :
    ∑ i, (r i)^2 ≤ 4 * (Fintype.card V : ℝ) * Aq a := by
  rw [← hrs, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_right (hr4 i) (hr0 i)

lemma Rr_total (h2 : ∀ i p, |a i p| ≤ 2) (σ : Equiv.Perm V) :
    ∑ u, ∑ v, (Rr a (σ * Equiv.swap u v) - Rr a σ)^2 ≤
      256 * (Fintype.card V : ℝ)^2 * Aq a := by
  set n := (Fintype.card V : ℝ) with hn
  set row : V → ℝ := fun i => ∑ p, (a i p)^2 with hrow
  set col : V → ℝ := fun p => ∑ j, (a j p)^2 with hcol
  have hrowle : ∑ i, (row i)^2 ≤ 4 * n * Aq a := by
    refine sum_sq_le_of a h2 row (fun i => sum_nonneg fun _ _ => sq_nonneg _) (fun i => ?_) rfl
    refine le_trans (sum_le_sum fun p _ => row_le a h2 i p) (le_of_eq ?_)
    simp only [sum_const, card_univ, nsmul_eq_mul, hn, mul_comm]
  have hcolle : ∑ i, (col i)^2 ≤ 4 * n * Aq a := by
    refine sum_sq_le_of a h2 col (fun i => sum_nonneg fun _ _ => sq_nonneg _) (fun i => ?_) ?_
    · refine le_trans (sum_le_sum fun p _ => row_le a h2 p i) (le_of_eq ?_)
      simp only [sum_const, card_univ, nsmul_eq_mul, hn, mul_comm]
    · unfold Aq; rw [sum_comm]
  refine le_trans (sum_le_sum fun u _ => sum_le_sum fun v _ => Rr_diff_sq a σ u v) ?_
  have e : ∑ u, ∑ v, 16 * ((row u)^2 + (row v)^2 + (col (σ u))^2 + (col (σ v))^2)
      = 32 * n * (∑ i, (row i)^2) + 32 * n * ∑ i, (col i)^2 := by
    rw [← Equiv.sum_comp σ (fun i => (col i)^2)]
    simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← hn]
    ring
  refine le_trans (le_of_eq e) ?_
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have h1 := mul_le_mul_of_nonneg_left hrowle (by positivity : (0:ℝ) ≤ 32 * n)
  have h3 := mul_le_mul_of_nonneg_left hcolle (by positivity : (0:ℝ) ≤ 32 * n)
  nlinarith

lemma Sq_total (h2 : ∀ i p, |a i p| ≤ 2) :
    ∑ σ : Equiv.Perm V, ∑ u, ∑ v, (Sq a (σ * Equiv.swap u v) - Sq a σ)^2 ≤
      64 * (Fintype.card V : ℝ)^2 * (Fintype.card (Equiv.Perm V) : ℝ) * Aq a := by
  set n := (Fintype.card V : ℝ) with hn
  set N := (Fintype.card (Equiv.Perm V) : ℝ) with hN
  let x : V → V → ℝ := fun i p => (a i p)^2
  have hpt : ∀ σ : Equiv.Perm V, ∀ u v, (Sq a (σ * Equiv.swap u v) - Sq a σ)^2 ≤
      16 * n^2 * (x u (σ v) + x v (σ u) + x u (σ u) + x v (σ v)) := by
    intro σ u v
    rw [Sq_diff, ← hn, mul_pow]
    have key : ∀ i p, (x i p)^2 ≤ 4 * x i p := by
      intro i p
      rw [sq]
      exact mul_le_mul_of_nonneg_right (row_le a h2 i p) (sq_nonneg _)
    have : (x u (σ v) + x v (σ u) - x u (σ u) - x v (σ v))^2 ≤
        16 * (x u (σ v) + x v (σ u) + x u (σ u) + x v (σ v)) := by
      have k1 := key u (σ v)
      have k2 := key v (σ u)
      have k3 := key u (σ u)
      have k4 := key v (σ v)
      nlinarith [sq_nonneg (x u (σ v) - x v (σ u)), sq_nonneg (x u (σ u) - x v (σ v)),
        sq_nonneg (x u (σ v) + x v (σ u) + x u (σ u) + x v (σ v))]
    have := mul_le_mul_of_nonneg_left this (sq_nonneg n)
    refine le_trans this (le_of_eq ?_)
    ring
  refine le_trans (sum_le_sum fun σ _ => sum_le_sum fun u _ => sum_le_sum fun v _ => hpt σ u v) ?_
  have e : ∀ σ : Equiv.Perm V, ∑ u, ∑ v, 16 * n^2 *
      (x u (σ v) + x v (σ u) + x u (σ u) + x v (σ v))
      = 32 * n^2 * Aq a + 32 * n^2 * (n * ∑ i, x i (σ i)) := by
    intro σ
    have A1 : ∑ u, ∑ v, x u (σ v) = Aq a :=
      sum_congr rfl fun u _ => Equiv.sum_comp σ (fun p => x u p)
    have A2 : ∑ u : V, ∑ v, x v (σ u) = Aq a := by rw [sum_comm]; exact A1
    have D1 : ∑ u : V, ∑ _v : V, x u (σ u) = n * ∑ i, x i (σ i) := by
      simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum, ← hn]
    have D2 : ∑ _u : V, ∑ v : V, x v (σ v) = n * ∑ i, x i (σ i) := by
      simp only [sum_const, card_univ, nsmul_eq_mul, ← hn]
    simp only [← mul_sum, sum_add_distrib (f := fun v => x _ (σ v) + x v (σ _) + x _ (σ _)),
      sum_add_distrib (f := fun v => x _ (σ v) + x v (σ _)),
      sum_add_distrib (f := fun v => x _ (σ v))]
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, A1, A2, D1, D2]
    ring
  rw [sum_congr rfl fun σ _ => e σ]
  have havg : n * ∑ σ : Equiv.Perm V, ∑ i, x i (σ i) = N * Aq a := by
    rw [sum_comm, mul_sum]
    rw [sum_congr rfl fun i _ => avg1 i (x i), ← mul_sum, ← hN]
    rfl
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← hN, ← mul_sum, ← mul_sum, havg]
  apply le_of_eq
  ring

lemma T0_var (h2 : ∀ i p, |a i p| ≤ 2) (μ : ℝ)
    (hμ : ∑ σ, T0 a σ = Fintype.card (Equiv.Perm V) * μ) (hn : 0 < (Fintype.card V : ℝ)) :
    ∑ σ, (T0 a σ - μ)^2 ≤
      640 * (Fintype.card V : ℝ) * (Fintype.card (Equiv.Perm V) : ℝ) * Aq a := by
  have hp := poinc_univ (T0 a) μ hμ
  have h1 : ∑ σ : Equiv.Perm V, ∑ u, ∑ v, (T0 a (σ * Equiv.swap u v) - T0 a σ)^2 ≤
      2 * (∑ σ : Equiv.Perm V, ∑ u, ∑ v, (Sq a (σ * Equiv.swap u v) - Sq a σ)^2)
      + 2 * (∑ σ : Equiv.Perm V, ∑ u, ∑ v, (Rr a (σ * Equiv.swap u v) - Rr a σ)^2) := by
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun σ _ => sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
    unfold T0
    nlinarith [sq_nonneg ((Sq a (σ * Equiv.swap u v) - Sq a σ)
      - (Rr a (σ * Equiv.swap u v) - Rr a σ))]
  have h3 := Sq_total a h2
  have h4 : ∑ σ : Equiv.Perm V, ∑ u, ∑ v, (Rr a (σ * Equiv.swap u v) - Rr a σ)^2 ≤
      (Fintype.card (Equiv.Perm V) : ℝ) * (256 * (Fintype.card V : ℝ)^2 * Aq a) := by
    refine le_trans (sum_le_sum fun σ _ => Rr_total a h2 σ) (le_of_eq ?_)
    rw [sum_const, card_univ, nsmul_eq_mul]
  have : (Fintype.card V : ℝ) * ∑ σ, (T0 a σ - μ)^2 ≤ (Fintype.card V : ℝ) *
      (640 * (Fintype.card V : ℝ) * (Fintype.card (Equiv.Perm V) : ℝ) * Aq a) := by
    nlinarith
  exact le_of_mul_le_mul_left this hn

/-! The characteristic function -/

noncomputable def ch (S t : ℝ) (σ : Equiv.Perm V) : ℂ :=
  Complex.exp (((t / S * Y a σ : ℝ) : ℂ) * Complex.I)

noncomputable def phi (S t : ℝ) : ℂ :=
  (∑ σ : Equiv.Perm V, ch a S t σ) / (Fintype.card (Equiv.Perm V) : ℂ)

noncomputable def dphi (S t : ℝ) : ℂ :=
  (∑ σ : Equiv.Perm V, ch a S t σ * (((Y a σ / S : ℝ) : ℂ) * Complex.I))
    / (Fintype.card (Equiv.Perm V) : ℂ)

lemma norm_ch (S t : ℝ) (σ : Equiv.Perm V) : ‖ch a S t σ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

lemma hasDeriv_phi (S t : ℝ) : HasDerivAt (phi a S) (dphi a S t) t := by
  unfold phi dphi
  refine HasDerivAt.div_const ?_ _
  refine HasDerivAt.fun_sum fun σ _ => ?_
  unfold ch
  have h1 : HasDerivAt (fun t : ℝ => ((t / S * Y a σ : ℝ) : ℂ) * Complex.I)
      (((Y a σ / S : ℝ) : ℂ) * Complex.I) t := by
    have h0 : HasDerivAt (fun t : ℝ => t / S * Y a σ) (Y a σ / S) t := by
      have := ((hasDerivAt_id t).div_const S).mul_const (Y a σ)
      simp only [id] at this
      have e : 1 / S * Y a σ = Y a σ / S := by ring
      rwa [e] at this
    exact h0.ofReal_comp.mul_const _
  exact h1.cexp

lemma stein_bound (hr : ∀ i, ∑ p, a i p = 0) (hc : ∀ p, ∑ i, a i p = 0)
    (h2 : ∀ i p, |a i p| ≤ 2) (S t : ℝ) (hn : 2 ≤ Fintype.card V) (hS : 8 ≤ S)
    (hSt : 8 * |t| ≤ S)
    (hY : ∑ σ, (Y a σ)^2 = Fintype.card (Equiv.Perm V) * S^2) :
    ‖dphi a S t + (t:ℂ) * phi a S t‖ ≤ (14 * |t| + 8 * t^2) / S := by
  set n := (Fintype.card V : ℝ) with hndef
  set N := (Fintype.card (Equiv.Perm V) : ℝ) with hNdef
  have hnR : (2:ℝ) ≤ n := by rw [hndef]; exact_mod_cast hn
  have hNpos : (0:ℝ) < N := by rw [hNdef]; exact_mod_cast Fintype.card_pos
  have hSpos : 0 < S := by linarith
  have hA : Aq a = (n - 1) * S^2 := by
    have := second_moment a hr hc hn
    rw [hY, ← hndef, ← hNdef] at this
    have h' : N * (Aq a - (n - 1) * S^2) = 0 := by linear_combination -this
    rcases mul_eq_zero.1 h' with h | h
    · exact absurd h hNpos.ne'
    · linarith
  have hA0 : 0 ≤ Aq a := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hA4 : Aq a ≤ 4 * n^2 := by
    refine le_trans (sum_le_sum fun i _ => sum_le_sum fun p _ => row_le a h2 i p) (le_of_eq ?_)
    simp only [sum_const, card_univ, nsmul_eq_mul, ← hndef]
    ring
  have hSn : S^2 ≤ 8 * n := by
    rw [hA] at hA4
    nlinarith [sq_nonneg S]
  -- total of T0
  have hDsq : ∑ σ, ∑ u, ∑ v, (Dl a σ u v)^2 = 4 * n * N * S^2 := by
    have h := stein_id a hr (fun y => (y:ℂ))
    have h' : 4 * n * ∑ σ, (Y a σ)^2 = ∑ σ, ∑ u, ∑ v, (Dl a σ u v)^2 := by
      have e : ∀ σ u v, (Dl a σ u v : ℂ) * ((Y a (σ * Equiv.swap u v) : ℂ) - (Y a σ : ℂ))
          = (((Dl a σ u v)^2 : ℝ) : ℂ) := by
        intro σ u v
        unfold Dl; push_cast; ring
      simp only [e] at h
      have e2 : ∀ σ, (Y a σ : ℂ) * (Y a σ : ℂ) = (((Y a σ)^2 : ℝ) : ℂ) := by
        intro σ; push_cast; ring
      simp only [e2] at h
      rw [hndef]
      exact_mod_cast h
    rw [← h', hY]; ring
  have hT0 : ∑ σ, T0 a σ = N * (n * S^2) := by
    have h := hDsq
    rw [sum_congr rfl fun σ _ => sum_Dl_sq a hr hc σ, ← mul_sum, sum_add_distrib,
      sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← hNdef, hY, hA] at h
    linear_combination (1/2 : ℝ) * h
  set T : Equiv.Perm V → ℝ := fun σ => (T0 a σ + Aq a + (Y a σ)^2) / (2 * n * S^2) with hTdef
  have hden : 0 < 2 * n * S^2 := by
    have : 0 < n := by linarith
    positivity
  have hDT : ∀ σ, ∑ u, ∑ v, (Dl a σ u v)^2 = 4 * n * S^2 * T σ := by
    intro σ
    rw [sum_Dl_sq a hr hc σ]
    simp only [hTdef]
    have : n ≠ 0 := by linarith
    field_simp
    ring
  have hET : ∑ σ, |T σ - 1| ≤ N * (14 / S) := by
    have hdec : ∀ σ, |T σ - 1| ≤ |T0 a σ - n * S^2| / (2 * n * S^2)
        + ((Y a σ)^2 + S^2) / (2 * n * S^2) := by
      intro σ
      have e : T σ - 1 = (T0 a σ - n * S^2) / (2 * n * S^2)
          + ((Y a σ)^2 - S^2) / (2 * n * S^2) := by
        simp only [hTdef, hA]
        have : n ≠ 0 := by linarith
        field_simp
        ring
      rw [e]
      refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
      · rw [abs_div, abs_of_pos hden]
      · rw [abs_div, abs_of_pos hden]
        refine div_le_div_of_nonneg_right ?_ hden.le
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg (Y a σ), sq_nonneg S]
    have hvar := T0_var a h2 (n * S^2) hT0 (by rw [← hndef]; linarith)
    rw [← hndef, ← hNdef] at hvar
    have h13 : ∑ σ, |T0 a σ - n * S^2| ≤ N * (26 * n * S) := by
      have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Equiv.Perm V)))
        (f := fun σ => |T0 a σ - n * S^2|)
      rw [card_univ, ← hNdef] at hcs
      simp only [sq_abs] at hcs
      have h5 : N * ∑ σ, (T0 a σ - n * S^2)^2 ≤ (N * (26 * n * S))^2 := by
        have h6 := mul_le_mul_of_nonneg_left hvar hNpos.le
        have h7 : Aq a ≤ n * S^2 := by rw [hA]; nlinarith [sq_nonneg S]
        have h8 : N * (640 * n * N * Aq a) ≤ N * (640 * n * N * (n * S^2)) := by
          apply mul_le_mul_of_nonneg_left _ hNpos.le
          apply mul_le_mul_of_nonneg_left h7
          have : 0 ≤ n := by linarith
          positivity
        have h9 : 0 ≤ (N * n * S)^2 := sq_nonneg _
        nlinarith
      have hb : 0 ≤ N * (26 * n * S) := by
        have : 0 ≤ n := by linarith
        positivity
      exact (abs_le_of_sq_le_sq' (le_trans hcs h5) hb).2
    refine le_trans (sum_le_sum fun σ _ => hdec σ) ?_
    rw [sum_add_distrib, ← sum_div, ← sum_div, sum_add_distrib, sum_const, card_univ,
      nsmul_eq_mul, ← hNdef, hY]
    have e1 : (∑ σ, |T0 a σ - n * S^2|) / (2 * n * S^2) ≤ N * (13 / S) := by
      rw [div_le_iff₀ hden]
      refine le_trans h13 (le_of_eq ?_)
      field_simp
      ring
    have e2 : (N * S^2 + N * S^2) / (2 * n * S^2) ≤ N * (1 / S) := by
      have h10 : (N * S^2 + N * S^2) / (2 * n * S^2) = N / n := by
        have : n ≠ 0 := by linarith
        field_simp
        ring
      rw [h10, mul_one_div]
      refine div_le_div_of_nonneg_left hNpos.le hSpos ?_
      nlinarith
    have : N * (14 / S) = N * (13 / S) + N * (1 / S) := by ring
    rw [this]
    exact add_le_add e1 e2
  -- the exponential identity
  set τ := t / S with hτ
  set f : ℝ → ℂ := fun y => Complex.exp (((τ * y : ℝ) : ℂ) * Complex.I) with hf
  have hch : ∀ σ, ch a S t σ = f (Y a σ) := fun σ => rfl
  have hDabs : ∀ σ u v, |Dl a σ u v| ≤ 8 := by
    intro σ u v
    rw [Dl_eq]
    have k1 := abs_le.1 (h2 u (σ v))
    have k2 := abs_le.1 (h2 v (σ u))
    have k3 := abs_le.1 (h2 u (σ u))
    have k4 := abs_le.1 (h2 v (σ v))
    rw [abs_le]
    constructor <;> linarith [k1.1, k1.2, k2.1, k2.2, k3.1, k3.2, k4.1, k4.2]
  let r : Equiv.Perm V → V → V → ℂ := fun σ u v =>
    Complex.exp (((τ * Dl a σ u v : ℝ) : ℂ) * Complex.I) - 1
      - ((τ * Dl a σ u v : ℝ) : ℂ) * Complex.I
  have hτabs : |τ| * 8 ≤ 1 := by
    rw [hτ, abs_div, abs_of_pos hSpos, div_mul_eq_mul_div, div_le_one hSpos]
    linarith
  have hrb : ∀ σ u v, ‖r σ u v‖ ≤ (τ * Dl a σ u v)^2 := by
    intro σ u v
    have hx : ‖((τ * Dl a σ u v : ℝ) : ℂ) * Complex.I‖ = |τ * Dl a σ u v| := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |τ * Dl a σ u v| ≤ 1 := by
      rw [abs_mul]
      exact le_trans (mul_le_mul_of_nonneg_left (hDabs σ u v) (abs_nonneg _)) hτabs
    have := Complex.norm_exp_sub_one_sub_id_le (x := ((τ * Dl a σ u v : ℝ) : ℂ) * Complex.I)
      (by rw [hx]; exact h1)
    rwa [hx, sq_abs] at this
  set err : ℂ := ∑ σ, ∑ u, ∑ v, (Dl a σ u v : ℂ) * f (Y a σ) * r σ u v with herr
  have herrb : ‖err‖ ≤ 8 * τ^2 * (4 * n * N * S^2) := by
    rw [← hDsq, herr, mul_sum]
    refine le_trans (norm_sum_le _ _) (sum_le_sum fun σ _ => ?_)
    rw [mul_sum]
    refine le_trans (norm_sum_le _ _) (sum_le_sum fun u _ => ?_)
    rw [mul_sum]
    refine le_trans (norm_sum_le _ _) (sum_le_sum fun v _ => ?_)
    rw [norm_mul, norm_mul]
    have hf1 : ‖f (Y a σ)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    rw [hf1, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have := mul_le_mul (hDabs σ u v) (hrb σ u v) (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 8)
    refine le_trans this (le_of_eq ?_)
    ring
  set M : ℂ := ∑ σ, f (Y a σ) * (T σ : ℂ) with hM
  have hid : 4 * (n:ℂ) * ∑ σ, (Y a σ : ℂ) * f (Y a σ)
      = (τ:ℂ) * Complex.I * (4 * (n:ℂ) * (S:ℂ)^2) * M + err := by
    have h := stein_id a hr f
    have hnc : (Fintype.card V : ℂ) = (n:ℂ) := by rw [hndef]; norm_cast
    rw [hnc] at h
    rw [h, hM, mul_sum, herr, ← sum_add_distrib]
    refine sum_congr rfl fun σ _ => ?_
    have hterm : ∀ u v, (Dl a σ u v : ℂ) * (f (Y a (σ * Equiv.swap u v)) - f (Y a σ))
        = (τ:ℂ) * Complex.I * f (Y a σ) * (((Dl a σ u v)^2 : ℝ) : ℂ)
          + (Dl a σ u v : ℂ) * f (Y a σ) * r σ u v := by
      intro u v
      have hY' : Y a (σ * Equiv.swap u v) = Y a σ + Dl a σ u v := by unfold Dl; ring
      have hfa : f (Y a (σ * Equiv.swap u v))
          = f (Y a σ) * Complex.exp (((τ * Dl a σ u v : ℝ) : ℂ) * Complex.I) := by
        simp only [hf]
        rw [← Complex.exp_add, hY']
        congr 1
        push_cast; ring
      rw [hfa]
      simp only [r]
      push_cast; ring
    simp only [hterm, sum_add_distrib, ← mul_sum]
    congr 1
    have : ∑ u, ∑ v, (((Dl a σ u v)^2 : ℝ) : ℂ) = 4 * (n:ℂ) * (S:ℂ)^2 * (T σ : ℂ) := by
      have := congrArg (fun x : ℝ => (x : ℂ)) (hDT σ)
      push_cast at this ⊢
      exact this
    rw [this]; ring
  have hNc : (Fintype.card (Equiv.Perm V) : ℂ) = (N:ℂ) := by rw [hNdef]; norm_cast
  have hnc0 : (n:ℂ) ≠ 0 := by
    have : n ≠ 0 := by linarith
    exact_mod_cast this
  have hSc0 : (S:ℂ) ≠ 0 := by exact_mod_cast hSpos.ne'
  have hNc0 : (N:ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
  have hdphi : dphi a S t = (∑ σ, (Y a σ : ℂ) * f (Y a σ)) * Complex.I / ((S:ℂ) * (N:ℂ)) := by
    unfold dphi
    rw [hNc]
    have : ∑ σ : Equiv.Perm V, ch a S t σ * (((Y a σ / S : ℝ) : ℂ) * Complex.I)
        = (∑ σ, (Y a σ : ℂ) * f (Y a σ)) * Complex.I / (S:ℂ) := by
      rw [sum_mul, sum_div]
      refine sum_congr rfl fun σ _ => ?_
      rw [hch]
      push_cast; ring
    rw [this, div_div]
  have hsum : (∑ σ, (Y a σ : ℂ) * f (Y a σ))
      = (τ:ℂ) * Complex.I * (S:ℂ)^2 * M + err / (4 * (n:ℂ)) := by
    field_simp
    linear_combination hid
  have hphi : phi a S t = (∑ σ, f (Y a σ)) / (N:ℂ) := by
    unfold phi
    rw [hNc]
    rfl
  have hMsub : M - ∑ σ, f (Y a σ) = ∑ σ, f (Y a σ) * ((T σ - 1 : ℝ) : ℂ) := by
    rw [hM, ← sum_sub_distrib]
    exact sum_congr rfl fun σ _ => by push_cast; ring
  have hkey : dphi a S t + (t:ℂ) * phi a S t
      = -(t:ℂ) * ((M - ∑ σ, f (Y a σ)) / (N:ℂ))
        + err * Complex.I / (4 * (n:ℂ) * (S:ℂ) * (N:ℂ)) := by
    have hτc : (τ:ℂ) = (t:ℂ) / (S:ℂ) := by rw [hτ]; push_cast; ring
    rw [hdphi, hphi, hsum, hτc]
    field_simp
    linear_combination ((t:ℂ) * (S:ℂ) * M * 4 * (n:ℂ)) * Complex.I_sq
  rw [hkey]
  refine le_trans (norm_add_le _ _) ?_
  have b1 : ‖-(t:ℂ) * ((M - ∑ σ, f (Y a σ)) / (N:ℂ))‖ ≤ |t| * (14 / S) := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, norm_div, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hNpos]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [div_le_iff₀ hNpos, hMsub]
    refine le_trans (norm_sum_le _ _) ?_
    have : ∀ σ, ‖f (Y a σ) * ((T σ - 1 : ℝ) : ℂ)‖ = |T σ - 1| := by
      intro σ
      have hf1 : ‖f (Y a σ)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
      rw [norm_mul, hf1, one_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [sum_congr rfl fun σ _ => this σ, mul_comm]
    exact hET
  have b2 : ‖err * Complex.I / (4 * (n:ℂ) * (S:ℂ) * (N:ℂ))‖ ≤ 8 * t^2 / S := by
    have hd : ‖(4 * (n:ℂ) * (S:ℂ) * (N:ℂ))‖ = 4 * n * S * N := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hSpos, abs_of_pos hNpos, abs_of_pos (by linarith : (0:ℝ) < n)]
      norm_num
    have hdpos : 0 < 4 * n * S * N := by
      have : 0 < n := by linarith
      positivity
    rw [norm_div, norm_mul, Complex.norm_I, mul_one, hd, div_le_iff₀ hdpos]
    refine le_trans herrb (le_of_eq ?_)
    rw [hτ]
    field_simp
  refine le_trans (add_le_add b1 b2) (le_of_eq ?_)
  ring

lemma phi_zero (S : ℝ) : phi a S 0 = 1 := by
  unfold phi ch
  have : (Fintype.card (Equiv.Perm V) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_pos.ne'
  simp [this]

lemma phi_close (hr : ∀ i, ∑ p, a i p = 0) (hc : ∀ p, ∑ i, a i p = 0)
    (h2 : ∀ i p, |a i p| ≤ 2) (S t : ℝ) (hn : 2 ≤ Fintype.card V) (hS : 8 ≤ S)
    (hSt : 8 * |t| ≤ S)
    (hY : ∑ σ, (Y a σ)^2 = Fintype.card (Equiv.Perm V) * S^2) :
    ‖phi a S t * Complex.exp ((t:ℂ)^2 / 2) - 1‖ ≤
      Real.exp (t^2 / 2) * ((14 * |t| + 8 * t^2) / S) * |t| := by
  set C := Real.exp (t^2 / 2) * ((14 * |t| + 8 * t^2) / S) with hC
  let ψ : ℝ → ℂ := fun u => phi a S u * Complex.exp ((u:ℂ)^2 / 2)
  have hder : ∀ u : ℝ, HasDerivAt ψ ((dphi a S u + (u:ℂ) * phi a S u)
      * Complex.exp ((u:ℂ)^2 / 2)) u := by
    intro u
    have h1 : HasDerivAt (fun u : ℝ => ((u:ℂ))^2 / 2) (u:ℂ) u := by
      have h0 : HasDerivAt (fun u : ℝ => (u:ℂ)) 1 u := by
        simpa using (hasDerivAt_id u).ofReal_comp
      have := (h0.pow 2).div_const 2
      refine this.congr_deriv ?_
      push_cast; ring
    refine ((hasDeriv_phi a S u).mul h1.cexp).congr_deriv ?_
    ring
  have hS0 : 0 < S := by linarith
  have hbound : ∀ u ∈ Set.uIcc (0:ℝ) t, ‖(dphi a S u + (u:ℂ) * phi a S u)
      * Complex.exp ((u:ℂ)^2 / 2)‖ ≤ C := by
    intro u hu
    have hut : |u| ≤ |t| := by
      have := Set.abs_sub_left_of_mem_uIcc hu
      simpa using this
    have hsq : u^2 ≤ t^2 := sq_le_sq.2 hut
    have hb := stein_bound a hr hc h2 S u hn hS (by linarith) hY
    have he : ‖Complex.exp ((u:ℂ)^2 / 2)‖ = Real.exp (u^2 / 2) := by
      have : ((u:ℂ)^2 / 2) = ((u^2/2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal]
    rw [norm_mul, he, hC, mul_comm (Real.exp (t^2/2))]
    refine mul_le_mul (le_trans hb ?_) (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le ?_
    · refine div_le_div_of_nonneg_right ?_ hS0.le
      linarith
    · positivity
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := ψ) (s := Set.uIcc (0:ℝ) t) (x := 0) (y := t) (C := C)
    (fun u _ => (hder u).hasDerivWithinAt) hbound (convex_uIcc _ _)
    Set.left_mem_uIcc Set.right_mem_uIcc
  have h0 : ψ 0 = 1 := by
    simp [ψ, phi_zero]
  rw [h0, sub_zero, Real.norm_eq_abs] at this
  exact this

/-! The limit theorem -/

noncomputable def lawM (S : ℝ) : Measure ℝ :=
  (Fintype.card (Equiv.Perm V) : ENNReal)⁻¹ •
    ∑ σ : Equiv.Perm V, Measure.dirac (Y a σ / S)

lemma lawM_apply (S : ℝ) (U : Set ℝ) [DecidablePred (fun σ : Equiv.Perm V => Y a σ / S ∈ U)]
    (hU : MeasurableSet U) :
    lawM a S U = (Fintype.card (Equiv.Perm V) : ENNReal)⁻¹ *
      ((univ.filter (fun σ : Equiv.Perm V => Y a σ / S ∈ U)).card : ENNReal) := by
  unfold lawM
  rw [Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul, ← sum_boole]
  congr 1
  refine sum_congr rfl fun σ _ => ?_
  rw [Measure.dirac_apply' _ hU, Set.indicator_apply]
  rfl

lemma lawM_prob (S : ℝ) : IsProbabilityMeasure (lawM a S) := by
  constructor
  have h0 : (Fintype.card (Equiv.Perm V) : ENNReal) ≠ 0 := by
    exact_mod_cast Fintype.card_pos.ne'
  unfold lawM
  rw [Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
  simp only [measure_univ, sum_const, card_univ, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel h0 (ENNReal.natCast_ne_top _)

lemma integral_diracs {α : Type*} (s : Finset α) (c : ENNReal) (x : α → ℝ) (f : ℝ → ℂ) :
    ∫ y, f y ∂(c • ∑ i ∈ s, Measure.dirac (x i)) = (c.toReal : ℂ) * ∑ i ∈ s, f (x i) := by
  rw [integral_smul_measure, integral_finsetSum_measure, Complex.real_smul]
  · simp only [integral_dirac]
  · intro i _
    exact integrable_dirac (by simp)

lemma charFun_lawM (S t : ℝ) : charFun (lawM a S) t = phi a S t := by
  rw [charFun_apply_real]
  unfold lawM
  rw [integral_diracs]
  unfold phi
  have h1 : ∀ σ : Equiv.Perm V, Complex.exp ((t:ℂ) * ((Y a σ / S : ℝ) : ℂ) * Complex.I)
      = ch a S t σ := by
    intro σ
    have : (t:ℂ) * ((Y a σ / S : ℝ) : ℂ) = ((t / S * Y a σ : ℝ) : ℂ) := by
      generalize Y a σ = y
      push_cast; ring
    rw [this]
    rfl
  have h2 : (((Fintype.card (Equiv.Perm V) : ENNReal)⁻¹).toReal : ℂ)
      = (Fintype.card (Equiv.Perm V) : ℂ)⁻¹ := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.ofReal_inv, Complex.ofReal_natCast]
  rw [sum_congr rfl fun σ _ => h1 σ, h2, div_eq_inv_mul]

lemma gauss_lower (h : ℝ) (hh : 0 ≤ h) :
    h * Real.sqrt (2 / Real.pi) * Real.exp (-h^2/2) ≤
      (gaussianReal 0 1 (Set.Ioo (-h) h)).toReal := by
  rw [gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo
      (fun x _ => gaussianPDFReal_nonneg _ _ _))]
  set c := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-h^2/2) with hc
  have h1 : ∀ x ∈ Set.Ioo (-h) h, c ≤ gaussianPDFReal 0 1 x := by
    intro x hx
    unfold gaussianPDFReal
    simp only [NNReal.coe_one, mul_one, sub_zero]
    rw [hc]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have : x^2 ≤ h^2 := by nlinarith [hx.1, hx.2]
    linarith
  have h2 := setIntegral_ge_of_const_le_real (μ := volume) measurableSet_Ioo
    (by simp) h1 (integrable_gaussianPDFReal 0 1).integrableOn
  rw [Real.volume_real_Ioo_of_le (by linarith)] at h2
  refine le_trans (le_of_eq ?_) h2
  have hs : Real.sqrt (2 / Real.pi) = 2 * (Real.sqrt (2 * Real.pi))⁻¹ := by
    have hp : 0 < Real.pi := Real.pi_pos
    have e : 2 / Real.pi = 2^2 / (2 * Real.pi) := by
      field_simp
    rw [e, Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num), div_eq_mul_inv]
  rw [hs, hc]
  ring



lemma clt (h δ : ℝ) (hh : 0 ≤ h) (hδ : 0 < δ) :
    ∃ S0 : ℝ, 8 ≤ S0 ∧ ∀ (n : ℕ) (a : Fin n → Fin n → ℝ) (S : ℝ), 2 ≤ n → S0 ≤ S →
      (∀ i, ∑ p, a i p = 0) → (∀ p, ∑ i, a i p = 0) → (∀ i p, |a i p| ≤ 2) →
      (∑ σ, (Y a σ)^2 = Fintype.card (Equiv.Perm (Fin n)) * S^2) →
      h * Real.sqrt (2 / Real.pi) * Real.exp (-h^2/2) - δ ≤
        ((univ.filter (fun σ : Equiv.Perm (Fin n) => |Y a σ| < h * S)).card : ℝ) /
          Fintype.card (Equiv.Perm (Fin n)) := by
  by_contra hcon
  push Not at hcon
  have hk : ∀ k : ℕ, ∃ (n : ℕ) (a : Fin n → Fin n → ℝ) (S : ℝ), 2 ≤ n ∧ (k:ℝ) + 8 ≤ S ∧
      (∀ i, ∑ p, a i p = 0) ∧ (∀ p, ∑ i, a i p = 0) ∧ (∀ i p, |a i p| ≤ 2) ∧
      (∑ σ, (Y a σ)^2 = Fintype.card (Equiv.Perm (Fin n)) * S^2) ∧
      ((univ.filter (fun σ : Equiv.Perm (Fin n) => |Y a σ| < h * S)).card : ℝ) /
          Fintype.card (Equiv.Perm (Fin n))
        < h * Real.sqrt (2 / Real.pi) * Real.exp (-h^2/2) - δ := by
    intro k
    exact hcon ((k:ℝ) + 8) (by have := Nat.cast_nonneg (α := ℝ) k; linarith)
  choose n a S hn hS hr hc h2 hY hbad using hk
  have hSpos : ∀ k, 0 < S k := fun k => by
    have := Nat.cast_nonneg (α := ℝ) k
    linarith [hS k]
  have hSlim : Tendsto S atTop atTop := by
    refine tendsto_atTop_mono (fun k => ?_) tendsto_natCast_atTop_atTop
    linarith [hS k]
  let μs : ℕ → ProbabilityMeasure ℝ := fun k => ⟨lawM (a k) (S k), lawM_prob _ _⟩
  let μ0 : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1, inferInstance⟩
  have hlim : Tendsto μs atTop (𝓝 μ0) := by
    rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
    intro t
    have e1 : ∀ k, charFun (μs k : Measure ℝ) t = phi (a k) (S k) t :=
      fun k => charFun_lawM _ _ _
    have e2 : charFun (μ0 : Measure ℝ) t = Complex.exp (-((t:ℂ)^2/2)) := by
      change charFun (gaussianReal 0 1) t = _
      rw [charFun_gaussianReal]
      congr 1
      push_cast; ring
    simp only [e1, e2]
    have hψ : Tendsto (fun k => phi (a k) (S k) t * Complex.exp ((t:ℂ)^2/2)) atTop (𝓝 1) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      set C := Real.exp (t^2/2) * (14 * |t| + 8 * t^2) * |t| with hC
      have hz : Tendsto (fun k => C / S k) atTop (𝓝 0) :=
        Tendsto.div_atTop tendsto_const_nhds hSlim
      refine squeeze_zero' (Eventually.of_forall fun k => norm_nonneg _) ?_ hz
      filter_upwards [hSlim.eventually_ge_atTop (8 * |t|)] with k hk
      have := phi_close (a k) (hr k) (hc k) (h2 k) (S k) t (by simpa using hn k)
        (by have := Nat.cast_nonneg (α := ℝ) k; linarith [hS k]) hk (hY k)
      refine le_trans this (le_of_eq ?_)
      rw [hC]; ring
    have := hψ.mul_const (Complex.exp (-((t:ℂ)^2/2)))
    rw [one_mul] at this
    refine this.congr fun k => ?_
    rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  have hport := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim
    (G := Set.Ioo (-h) h) isOpen_Ioo
  set g := h * Real.sqrt (2 / Real.pi) * Real.exp (-h^2/2) with hg
  have hup : ∀ k, (μs k : Measure ℝ) (Set.Ioo (-h) h) ≤ ENNReal.ofReal (g - δ) := by
    intro k
    classical
    change lawM (a k) (S k) (Set.Ioo (-h) h) ≤ _
    rw [lawM_apply _ _ _ measurableSet_Ioo]
    have hf : (univ.filter (fun σ : Equiv.Perm (Fin (n k)) => Y (a k) σ / S k ∈ Set.Ioo (-h) h))
        = univ.filter (fun σ => |Y (a k) σ| < h * S k) := by
      refine filter_congr fun σ _ => ?_
      rw [Set.mem_Ioo, lt_div_iff₀ (hSpos k), div_lt_iff₀ (hSpos k), abs_lt, neg_mul]
    rw [hf]
    have hNpos : (0:ℝ) < Fintype.card (Equiv.Perm (Fin (n k))) := by
      exact_mod_cast Fintype.card_pos
    have hb := (hbad k).le
    refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal hb)
    rw [ENNReal.ofReal_div_of_pos hNpos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
      div_eq_mul_inv, mul_comm]
  have h3 : (μ0 : Measure ℝ) (Set.Ioo (-h) h) ≤ ENNReal.ofReal (g - δ) :=
    le_trans hport (le_trans (liminf_le_liminf (Eventually.of_forall hup))
      (le_of_eq (liminf_const _)))
  have h4 := gauss_lower h hh
  rw [← hg] at h4
  have h5 : (gaussianReal 0 1 (Set.Ioo (-h) h)).toReal ≤ (ENNReal.ofReal (g - δ)).toReal :=
    ENNReal.toReal_mono ENNReal.ofReal_ne_top h3
  rw [ENNReal.toReal_ofReal'] at h5
  have h6 := le_trans h4 h5
  have hg0 : 0 ≤ g := by rw [hg]; positivity
  rcases le_max_iff.1 h6 with h7 | h7
  · linarith
  · have : g = 0 := le_antisymm h7 hg0
    have hb := hbad 0
    rw [this] at hb
    have : (0:ℝ) ≤ ((univ.filter (fun σ : Equiv.Perm (Fin (n 0)) => |Y (a 0) σ| < h * S 0)).card : ℝ)
        / Fintype.card (Equiv.Perm (Fin (n 0))) := by positivity
    linarith

/-! Covering a window by adjacent pairs -/

lemma pair_cover {α : Type*} (U W : Finset α) (hits : α → ℕ) (μ w : ℝ) (hw : 0 ≤ w)
    (c : ℕ) (hW : W ⊆ U) (hwin : ∀ x ∈ W, |(hits x : ℝ) - μ| < w)
    (hc : ∀ j : ℕ, (U.filter (fun x => j ≤ hits x ∧ hits x ≤ j+1)).card ≤ c) :
    (W.card : ℝ) ≤ (w + 2) * c := by
  classical
  set j0 := ⌈μ - w⌉₊ with hj0
  set K := ⌊w + 1/2⌋₊ + 1 with hK
  have hsub : W ⊆ (range K).biUnion (fun i =>
      U.filter (fun x => j0 + 2*i ≤ hits x ∧ hits x ≤ j0 + 2*i + 1)) := by
    intro x hx
    have h1 := abs_lt.1 (hwin x hx)
    have hlow : j0 ≤ hits x := by
      rw [hj0, Nat.ceil_le]; linarith [h1.1]
    have hj0' : μ - w ≤ (j0:ℝ) := Nat.le_ceil _
    rw [mem_biUnion]
    refine ⟨(hits x - j0) / 2, ?_, ?_⟩
    · rw [mem_range, hK, Nat.lt_add_one_iff]
      refine Nat.le_floor ?_
      have h3 : 2 * ((hits x - j0) / 2) ≤ hits x - j0 := Nat.mul_div_le _ _
      have h4 : (2:ℝ) * (((hits x - j0) / 2 : ℕ) : ℝ) ≤ (hits x : ℝ) - j0 := by
        have : ((2 * ((hits x - j0) / 2) : ℕ) : ℝ) ≤ ((hits x - j0 : ℕ) : ℝ) := by
          exact_mod_cast h3
        rw [Nat.cast_mul, Nat.cast_sub hlow] at this
        exact_mod_cast this
      linarith [h1.2]
    · rw [mem_filter]
      exact ⟨hW hx, by omega, by omega⟩
  have h1 : W.card ≤ K * c := by
    refine le_trans (card_le_card hsub) (le_trans card_biUnion_le ?_)
    refine le_trans (sum_le_sum fun i _ => hc (j0 + 2*i)) ?_
    rw [sum_const, card_range, smul_eq_mul]
  have h2 : (K:ℝ) ≤ w + 2 := by
    have := Nat.floor_le (by linarith : (0:ℝ) ≤ w + 1/2)
    rw [hK]; push_cast; linarith
  have h3 : (W.card : ℝ) ≤ (K:ℝ) * c := by exact_mod_cast h1
  exact le_trans h3 (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _))

/-! The antichain bound for a lattice piece -/

lemma piece_bound {n : ℕ} (P : Finset (Fin n × Fin n)) (F : Finset (Finset (Fin n × Fin n)))
    (hlegal : ∀ X ∈ F, ∃ σ : Equiv.Perm (Fin n), ∀ i j, (i,j) ∈ X ↔ σ i = j)
    (hclosed : ∀ X ∈ F, ∀ Y ∈ F,
      (((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P)) ∈ F ∧ (((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)) ∈ F)
    (j : ℕ) :
    (F.filter (fun X => j ≤ (X ∩ P).card ∧ (X ∩ P).card ≤ j+1)).card ≤
      (n/2).choose ((n/2)/2) := by
  classical
  rcases F.eq_empty_or_nonempty with rfl | hne
  · simp
  let meet : Finset (Fin n × Fin n) → Finset (Fin n × Fin n) → Finset (Fin n × Fin n) :=
    fun X Y => ((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P)
  let join : Finset (Fin n × Fin n) → Finset (Fin n × Fin n) → Finset (Fin n × Fin n) :=
    fun X Y => ((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)
  let le : Finset (Fin n × Fin n) → Finset (Fin n × Fin n) → Prop :=
    fun X Y => ∀ c, (c ∉ P → c ∈ X → c ∈ Y) ∧ (c ∈ P → c ∈ Y → c ∈ X)
  have hmeet : ∀ X Y, le (meet X Y) X ∧ le (meet X Y) Y := by
    intro X Y
    refine ⟨fun c => ?_, fun c => ?_⟩ <;>
      simp only [meet, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter] <;> tauto
  have hjoin : ∀ X Y, le X (join X Y) ∧ le Y (join X Y) := by
    intro X Y
    refine ⟨fun c => ?_, fun c => ?_⟩ <;>
      simp only [join, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter] <;> tauto
  have htrans : ∀ X Y Z, le X Y → le Y Z → le X Z := by
    intro X Y Z h1 h2 c
    exact ⟨fun hc hx => (h2 c).1 hc ((h1 c).1 hc hx), fun hc hz => (h1 c).2 hc ((h2 c).2 hc hz)⟩
  have hext : ∀ (op : Finset (Fin n × Fin n) → Finset (Fin n × Fin n) → Finset (Fin n × Fin n))
      (R : Finset (Fin n × Fin n) → Finset (Fin n × Fin n) → Prop),
      (∀ X Y Z, R X Y → R Y Z → R X Z) → (∀ X Y, R (op X Y) X ∧ R (op X Y) Y) →
      (∀ X ∈ F, ∀ Y ∈ F, op X Y ∈ F) → ∀ H : Finset (Finset (Fin n × Fin n)), H ⊆ F →
      H.Nonempty → ∃ Z ∈ F, ∀ X ∈ H, R Z X := by
    intro op R ht hop hcl H
    induction H using Finset.induction with
    | empty => intro _ h; exact absurd h (by simp)
    | insert X H _ ih =>
      intro hsub _
      have hXF : X ∈ F := hsub (mem_insert_self _ _)
      rcases H.eq_empty_or_nonempty with rfl | hH
      · refine ⟨op X X, hcl X hXF X hXF, fun Y hY => ?_⟩
        rw [mem_insert] at hY
        rcases hY with rfl | hY
        · exact (hop Y Y).1
        · simp at hY
      · obtain ⟨Z, hZF, hZ⟩ := ih (fun Y hY => hsub (mem_insert_of_mem hY)) hH
        refine ⟨op X Z, hcl X hXF Z hZF, fun Y hY => ?_⟩
        rw [mem_insert] at hY
        rcases hY with rfl | hY
        · exact (hop Y Z).1
        · exact ht _ _ _ (hop X Z).2 (hZ Y hY)
  obtain ⟨Z0, hZ0F, hZ0⟩ := hext meet le htrans hmeet
    (fun X hX Y hY => (hclosed X hX Y hY).1) F subset_rfl hne
  obtain ⟨Z1, hZ1F, hZ1⟩ := hext join (fun X Y => le Y X)
    (fun X Y Z h1 h2 => htrans _ _ _ h2 h1) hjoin
    (fun X hX Y hY => (hclosed X hX Y hY).2) F subset_rfl hne
  obtain ⟨σ0, h0⟩ := hlegal Z0 hZ0F
  obtain ⟨σ1, h1⟩ := hlegal Z1 hZ1F
  have hex : ∀ X : Finset (Fin n × Fin n), ∃ σ : Equiv.Perm (Fin n),
      X ∈ F → ∀ i j, (i,j) ∈ X ↔ σ i = j := by
    intro X
    by_cases hX : X ∈ F
    · obtain ⟨σ, h⟩ := hlegal X hX
      exact ⟨σ, fun _ => h⟩
    · exact ⟨1, fun h => absurd h hX⟩
  choose p hp using hex
  have hmemX : ∀ X ∈ F, ∀ i, (i, p X i) ∈ X := fun X hX i => (hp X hX i _).2 rfl
  have htwo : ∀ X ∈ F, ∀ i, p X i = σ0 i ∨ p X i = σ1 i := by
    intro X hX i
    have hm := hmemX X hX i
    by_cases hP : (i, p X i) ∈ P
    · left
      exact ((h0 i _).1 ((hZ0 X hX _).2 hP hm)).symm
    · right
      exact ((h1 i _).1 ((hZ1 X hX _).1 hP hm)).symm
  have hmoved : ∀ i, σ0 i ≠ σ1 i → (i, σ0 i) ∈ P ∧ (i, σ1 i) ∉ P := by
    intro i hi
    have m0 : (i, σ0 i) ∈ Z0 := (h0 i _).2 rfl
    have m1 : (i, σ1 i) ∈ Z1 := (h1 i _).2 rfl
    have h01 := hZ0 Z1 hZ1F
    constructor
    · by_contra hP
      have := (h01 _).1 hP m0
      exact hi ((h1 i _).1 this).symm
    · intro hP
      have := (h01 _).2 hP m1
      exact hi ((h0 i _).1 this)
  set τ : Equiv.Perm (Fin n) := σ0⁻¹ * σ1 with hτ
  have hστ : ∀ i, σ0 (τ i) = σ1 i := by
    intro i
    simp [hτ]
  have hτfix : ∀ i, τ i ≠ i ↔ σ0 i ≠ σ1 i := by
    intro i
    constructor
    · intro h heq
      apply h
      apply σ0.injective
      rw [hστ, heq]
    · intro h heq
      apply h
      rw [← hστ, heq]
  have hstep : ∀ X ∈ F, ∀ i, σ0 i ≠ σ1 i → p X i = σ1 i → p X (τ i) = σ1 (τ i) := by
    intro X hX i hi h
    rcases htwo X hX (τ i) with h' | h'
    · rw [hστ, ← h] at h'
      have := (p X).injective h'
      exact absurd this ((hτfix i).2 hi)
    · exact h'
  have hinv : ∀ X ∈ F, ∀ i, σ0 i ≠ σ1 i → p X i = σ1 i → ∀ k : ℕ,
      σ0 ((τ^k) i) ≠ σ1 ((τ^k) i) ∧ p X ((τ^k) i) = σ1 ((τ^k) i) := by
    intro X hX i hi h k
    induction k with
    | zero => simpa using ⟨hi, h⟩
    | succ k ih =>
      have e : (τ^(k+1)) i = τ ((τ^k) i) := by
        rw [pow_succ', Equiv.Perm.mul_apply]
      rw [e]
      refine ⟨(hτfix _).1 ?_, hstep X hX _ ih.1 ih.2⟩
      intro hc
      exact (hτfix _).2 ih.1 (τ.injective hc)
  have hcycle : ∀ X ∈ F, ∀ x y, σ0 x ≠ σ1 x → p X x = σ1 x → τ.SameCycle x y →
      p X y = σ1 y := by
    intro X hX x y hx h hxy
    obtain ⟨k, hk⟩ := hxy.exists_nat_pow_eq
    rw [← hk]
    exact (hinv X hX x hx h k).2
  let T : Finset (Fin n × Fin n) → Finset (Equiv.Perm (Fin n)) := fun X =>
    τ.cycleFactorsFinset.filter (fun c => ∀ i ∈ c.support, p X i = σ1 i)
  let R : Finset (Fin n × Fin n) → Finset (Fin n) := fun X =>
    univ.filter (fun i => σ0 i ≠ σ1 i ∧ p X i = σ1 i)
  have hmemc : ∀ i, σ0 i ≠ σ1 i → τ.cycleOf i ∈ τ.cycleFactorsFinset := by
    intro i hi
    rw [Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff, Equiv.Perm.mem_support]
    exact (hτfix i).2 hi
  have hRT : ∀ X ∈ F, ∀ i, σ0 i ≠ σ1 i → (p X i = σ1 i ↔ τ.cycleOf i ∈ T X) := by
    intro X hX i hi
    have hsupp : i ∈ τ.support := Equiv.Perm.mem_support.2 ((hτfix i).2 hi)
    simp only [T, mem_filter]
    constructor
    · intro h
      refine ⟨hmemc i hi, fun y hy => ?_⟩
      rw [Equiv.Perm.mem_support_cycleOf_iff] at hy
      exact hcycle X hX i y hi h hy.1
    · intro h
      exact h.2 i (Equiv.Perm.mem_support_cycleOf_iff.2 ⟨Equiv.Perm.SameCycle.refl _ _, hsupp⟩)
  have hXeq : ∀ X ∈ F, ∀ Y ∈ F, T X = T Y → X = Y := by
    intro X hX Y hY h
    have hpXY : p X = p Y := by
      ext i : 1
      by_cases hi : σ0 i = σ1 i
      · rcases htwo X hX i with a | a <;> rcases htwo Y hY i with b | b <;>
          simp only [a, b, hi]
      · have e : p X i = σ1 i ↔ p Y i = σ1 i := by
          rw [hRT X hX i hi, hRT Y hY i hi, h]
        rcases htwo X hX i with a | a
        · rcases htwo Y hY i with b | b
          · rw [a, b]
          · rw [e.2 b, b]
        · rw [a, e.1 a]
    ext ⟨i, k⟩
    rw [hp X hX, hp Y hY, hpXY]
  have hhits : ∀ X ∈ F, (X ∩ P).card + (R X).card =
      (univ.filter (fun i => (i, σ0 i) ∈ P)).card := by
    intro X hX
    have hXP : (X ∩ P).card = (univ.filter (fun i => (i, p X i) ∈ P)).card := by
      have : X ∩ P = (univ.filter (fun i => (i, p X i) ∈ P)).image (fun i => (i, p X i)) := by
        ext ⟨i, k⟩
        simp only [mem_inter, mem_image, mem_filter, mem_univ, true_and, Prod.mk.injEq]
        constructor
        · rintro ⟨a, b⟩
          have e := (hp X hX i k).1 a
          exact ⟨i, by rw [e]; exact b, rfl, e⟩
        · rintro ⟨i', a, rfl, rfl⟩
          exact ⟨hmemX X hX i', a⟩
      rw [this, card_image_of_injective]
      intro x y h
      exact (Prod.mk.injEq _ _ _ _ ▸ h).1
    rw [hXP]
    have hdisj : Disjoint (univ.filter (fun i => (i, p X i) ∈ P)) (R X) := by
      rw [disjoint_left]
      intro i hi hR
      simp only [R, mem_filter, mem_univ, true_and] at hi hR
      rw [hR.2] at hi
      exact (hmoved i hR.1).2 hi
    rw [← card_union_of_disjoint hdisj]
    congr 1
    ext i
    simp only [R, mem_union, mem_filter, mem_univ, true_and]
    by_cases hi : σ0 i = σ1 i
    · have : p X i = σ0 i := by
        rcases htwo X hX i with a | a
        · exact a
        · rw [a, hi]
      rw [this]
      simp [hi]
    · rcases htwo X hX i with a | a
      · rw [a]
        simp [hi, (hmoved i hi).1]
      · rw [a]
        simp [hi, (hmoved i hi).1]
  set Fj := F.filter (fun X => j ≤ (X ∩ P).card ∧ (X ∩ P).card ≤ j+1) with hFj
  let ι := {c // c ∈ τ.cycleFactorsFinset}
  let T' : Finset (Fin n × Fin n) → Finset ι := fun X =>
    univ.filter (fun c : ι => c.1 ∈ T X)
  have hT' : ∀ X Y, T' X ⊆ T' Y → T X ⊆ T Y := by
    intro X Y h c hc
    have hc' : c ∈ τ.cycleFactorsFinset := (mem_filter.1 hc).1
    have : (⟨c, hc'⟩ : ι) ∈ T' X := mem_filter.2 ⟨mem_univ _, hc⟩
    exact (mem_filter.1 (h this)).2
  have hinj : Set.InjOn T' Fj := by
    intro X hX Y hY h
    refine hXeq X (mem_filter.1 hX).1 Y (mem_filter.1 hY).1 ?_
    exact Subset.antisymm (hT' X Y h.subset) (hT' Y X h.symm.subset)
  have hanti : IsAntichain (· ⊆ ·) ((Fj.image T' : Finset (Finset ι)) : Set (Finset ι)) := by
    intro s hs t ht hst hsub
    rw [mem_coe, mem_image] at hs ht
    obtain ⟨X, hX, rfl⟩ := hs
    obtain ⟨Y, hY, rfl⟩ := ht
    have hXF := (mem_filter.1 hX).1
    have hYF := (mem_filter.1 hY).1
    have hTT : T X ⊆ T Y := hT' X Y hsub
    have hRsub : R X ⊆ R Y := by
      intro i hi
      simp only [R, mem_filter, mem_univ, true_and] at hi ⊢
      exact ⟨hi.1, (hRT Y hYF i hi.1).2 (hTT ((hRT X hXF i hi.1).1 hi.2))⟩
    have hnot : ¬ T Y ⊆ T X := by
      intro h
      apply hst
      rw [hXeq X hXF Y hYF (Subset.antisymm hTT h)]
    obtain ⟨c, hcY, hcX⟩ := not_subset.1 hnot
    have hcf : c ∈ τ.cycleFactorsFinset := (mem_filter.1 hcY).1
    have hcyc := (Equiv.Perm.mem_cycleFactorsFinset_iff.1 hcf)
    have h2c : 2 ≤ c.support.card := hcyc.1.two_le_card_support
    have hsup : c.support ⊆ R Y \ R X := by
      intro i hi
      have hiτ : i ∈ τ.support := Equiv.Perm.mem_cycleFactorsFinset_support_le hcf hi
      have hmv : σ0 i ≠ σ1 i := (hτfix i).1 (Equiv.Perm.mem_support.1 hiτ)
      have hceq : c = τ.cycleOf i := Equiv.Perm.cycle_is_cycleOf hi hcf
      rw [Finset.mem_sdiff]
      simp only [R, mem_filter, mem_univ, true_and]
      refine ⟨⟨hmv, (mem_filter.1 hcY).2 i hi⟩, fun h => ?_⟩
      apply hcX
      rw [hceq]
      exact (hRT X hXF i hmv).1 h.2
    have h3 := card_le_card hsup
    rw [card_sdiff_of_subset hRsub] at h3
    have h4 := card_le_card hRsub
    have h5 := hhits X hXF
    have h6 := hhits Y hYF
    have h7 := (mem_filter.1 hX).2
    have h8 := (mem_filter.1 hY).2
    omega
  have hsp := hanti.sperner
  rw [card_image_of_injOn hinj] at hsp
  have hι : Fintype.card ι ≤ n/2 := by
    have h1 : Fintype.card ι = τ.cycleFactorsFinset.card := Fintype.card_coe _
    have h2 : τ.cycleType.card = τ.cycleFactorsFinset.card := by
      rw [Equiv.Perm.cycleType_def, Multiset.card_map]
      rfl
    have h3 : τ.cycleType.card • 2 ≤ τ.cycleType.sum :=
      Multiset.card_nsmul_le_sum (fun x hx => Equiv.Perm.two_le_of_mem_cycleType hx)
    rw [Equiv.Perm.sum_cycleType, smul_eq_mul] at h3
    have h4 : τ.support.card ≤ n := by
      refine le_trans (card_le_univ _) (by simp)
    omega
  refine le_trans hsp (le_trans (Nat.choose_le_choose _ hι) ?_)
  exact Nat.choose_le_middle _ _

/-! The doubly centred mask -/

lemma mask_data (n : ℕ) (hn : 0 < n) (P : Finset (Fin n × Fin n)) (μ : ℝ)
    (hμ : μ = (P.card : ℝ) / n) :
    ∃ a : Fin n → Fin n → ℝ, (∀ i, ∑ p, a i p = 0) ∧ (∀ p, ∑ i, a i p = 0) ∧
      (∀ i p, |a i p| ≤ 2) ∧ ∀ σ : Equiv.Perm (Fin n),
        Y a σ = ((univ.filter (fun i => (i, σ i) ∈ P)).card : ℝ) - μ := by
  set e : Fin n → Fin n → ℝ := fun i p => if (i,p) ∈ P then 1 else 0 with he
  set r : Fin n → ℝ := fun i => ∑ p, e i p with hr
  set c : Fin n → ℝ := fun p => ∑ i, e i p with hc
  set m : ℝ := (P.card : ℝ) with hm
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hn0 : (n:ℝ) ≠ 0 := hn'.ne'
  have hrm : ∑ i, r i = m := by
    simp only [hr, he]
    rw [← Fintype.sum_prod_type' (f := fun i p => if (i,p) ∈ P then (1:ℝ) else 0)]
    rw [sum_boole, hm]
    congr 2
    ext x; simp
  have hcm : ∑ p, c p = m := by
    rw [← hrm]
    simp only [hr, hc]
    rw [sum_comm]
  have e0 : ∀ i p, 0 ≤ e i p ∧ e i p ≤ 1 := by
    intro i p; simp only [he]; split_ifs <;> norm_num
  have rb : ∀ i, 0 ≤ r i / n ∧ r i / n ≤ 1 := by
    intro i
    refine ⟨div_nonneg (sum_nonneg fun p _ => (e0 i p).1) hn'.le, ?_⟩
    rw [div_le_one hn']
    refine le_trans (sum_le_sum fun p _ => (e0 i p).2) (le_of_eq (by simp))
  have cb : ∀ p, 0 ≤ c p / n ∧ c p / n ≤ 1 := by
    intro p
    refine ⟨div_nonneg (sum_nonneg fun i _ => (e0 i p).1) hn'.le, ?_⟩
    rw [div_le_one hn']
    refine le_trans (sum_le_sum fun i _ => (e0 i p).2) (le_of_eq (by simp))
  have mb : 0 ≤ m / (n:ℝ)^2 ∧ m / (n:ℝ)^2 ≤ 1 := by
    refine ⟨div_nonneg (Nat.cast_nonneg _) (sq_nonneg _), ?_⟩
    rw [div_le_one (by positivity)]
    have : P.card ≤ n * n := le_trans (card_le_univ _) (by simp)
    rw [hm, sq]
    exact_mod_cast this
  refine ⟨fun i p => e i p - r i / n - c p / n + m / (n:ℝ)^2, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← sum_div univ c, hcm]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    change r i - _ - _ + _ = 0
    field_simp
    ring
  · intro p
    rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← sum_div univ r, hrm]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    change c p - _ - _ + _ = 0
    field_simp
    ring
  · intro i p
    rw [abs_le]
    constructor <;> linarith [(e0 i p).1, (e0 i p).2, (rb i).1, (rb i).2, (cb p).1, (cb p).2,
      mb.1, mb.2]
  · intro σ
    unfold Y
    rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← sum_div univ r, hrm,
      ← sum_div univ (fun i => c (σ i)), Equiv.sum_comp σ c, hcm]
    have h1 : ∑ i, e i (σ i) = ((univ.filter (fun i => (i, σ i) ∈ P)).card : ℝ) := by
      simp only [he]
      rw [sum_boole]
    rw [h1, hμ]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring

lemma mean_eq (n : ℕ) (hn : 0 < n) (P : Finset (Fin n × Fin n)) :
    (∑ σ : Equiv.Perm (Fin n), ((univ.filter (fun i => (i, σ i) ∈ P)).card : ℝ))
      / (n.factorial : ℝ) = (P.card : ℝ) / n := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  have h1 : (n:ℝ) * ∑ σ : Equiv.Perm (Fin n), ((univ.filter (fun i => (i, σ i) ∈ P)).card : ℝ)
      = (n.factorial : ℝ) * P.card := by
    have h2 : ∀ σ : Equiv.Perm (Fin n), ((univ.filter (fun i => (i, σ i) ∈ P)).card : ℝ)
        = ∑ i, if (i, σ i) ∈ P then (1:ℝ) else 0 := fun σ => (sum_boole _ _).symm
    rw [sum_congr rfl fun σ _ => h2 σ, sum_comm, mul_sum]
    have h3 : ∀ i : Fin n, (n:ℝ) * ∑ σ : Equiv.Perm (Fin n),
        (if (i, σ i) ∈ P then (1:ℝ) else 0)
        = (n.factorial : ℝ) * ∑ p, if (i,p) ∈ P then (1:ℝ) else 0 := by
      intro i
      have := avg1 i (fun p => if (i,p) ∈ P then (1:ℝ) else 0)
      rwa [Fintype.card_perm, Fintype.card_fin] at this
    rw [sum_congr rfl fun i _ => h3 i, ← mul_sum]
    congr 1
    rw [← Fintype.sum_prod_type' (f := fun i p => if (i,p) ∈ P then (1:ℝ) else 0)]
    rw [sum_boole]
    congr 2
    ext x; simp
  rw [div_eq_div_iff hf hn']
  linear_combination h1

/-! Anticoncentration from below -/

lemma sqrt_two_div_pi_le_one : Real.sqrt (2 / Real.pi) ≤ 1 := by
  rw [Real.sqrt_le_one, div_le_one Real.pi_pos]
  exact Real.two_le_pi

lemma main_bound (ε : ℝ) (hε : 0 < ε) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ)
    (P : Finset (Fin n × Fin n)) (hits : Equiv.Perm (Fin n) → ℕ) (μ s : ℝ),
    (∀ σ, hits σ = (univ.filter (fun i => (i, σ i) ∈ P)).card) →
    μ = (∑ σ, (hits σ : ℝ)) / (n.factorial : ℝ) →
    s = Real.sqrt ((∑ σ, ((hits σ : ℝ) - μ)^2) / (n.factorial : ℝ)) →
    ∀ c : ℕ, (∀ j : ℕ, (univ.filter (fun σ => j ≤ hits σ ∧ hits σ ≤ j+1)).card ≤ c) →
      (Real.sqrt (2 / Real.pi) - ε) * (n.factorial : ℝ) ≤ (s + K) * c := by
  set C := Real.sqrt (2 / Real.pi) with hC
  have hC0 : 0 ≤ C := Real.sqrt_nonneg _
  have hC1 : C ≤ 1 := sqrt_two_div_pi_le_one
  set h := min 1 ε with hh
  have hhpos : 0 < h := lt_min one_pos hε
  have hh1 : h ≤ 1 := min_le_left _ _
  have hhε : h ≤ ε := min_le_right _ _
  obtain ⟨S0, hS0, hclt⟩ := clt h (h * ε / 2) hhpos.le (by positivity)
  set K := max (2 / h) (2 * (2 * S0 + 3)) with hK
  have hK0 : 0 ≤ K := le_trans (by positivity) (le_max_left _ _)
  refine ⟨K, hK0, ?_⟩
  intro n P hits μ s hhits hμ hs c hc
  set N := (n.factorial : ℝ) with hN
  have hNpos : 0 < N := by rw [hN]; exact_mod_cast Nat.factorial_pos n
  have hcardN : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) = N := by
    rw [Fintype.card_perm, Fintype.card_fin]
  have hs0 : 0 ≤ s := by rw [hs]; exact Real.sqrt_nonneg _
  have hs2 : ∑ σ, ((hits σ : ℝ) - μ)^2 = N * s^2 := by
    rw [hs, Real.sq_sqrt (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) hNpos.le)]
    field_simp
  have hc0 : (0:ℝ) ≤ c := Nat.cast_nonneg _
  rcases lt_or_ge s S0 with hsmall | hbig
  · set w := 2 * s + 1 with hw
    have hwpos : 0 < w := by rw [hw]; linarith
    set W := univ.filter (fun σ => |(hits σ : ℝ) - μ| < w) with hW
    set B := univ.filter (fun σ => ¬ |(hits σ : ℝ) - μ| < w) with hB
    have hsplit : (W.card : ℝ) + B.card = N := by
      rw [← hcardN, hW, hB]
      exact_mod_cast card_filter_add_card_filter_not
        (s := (univ : Finset (Equiv.Perm (Fin n)))) (fun σ => |(hits σ : ℝ) - μ| < w)
    have hcheb : (B.card : ℝ) * w^2 ≤ N * s^2 := by
      rw [← hs2, ← nsmul_eq_mul, ← sum_const]
      refine le_trans (sum_le_sum fun σ hσ => ?_)
        (sum_le_sum_of_subset_of_nonneg (subset_univ B) (fun _ _ _ => sq_nonneg _))
      rw [hB, mem_filter, not_lt] at hσ
      have := pow_le_pow_left₀ hwpos.le hσ.2 2
      rwa [sq_abs] at this
    have hB4 : (B.card : ℝ) ≤ N / 4 := by
      have h1 : N * s^2 ≤ N / 4 * w^2 := by
        have : 4 * s^2 ≤ w^2 := by rw [hw]; nlinarith
        have := mul_le_mul_of_nonneg_left this hNpos.le
        linarith
      exact le_of_mul_le_mul_right (le_trans hcheb h1) (by positivity)
    have hcov := pair_cover univ W hits μ w hwpos.le c (subset_univ _)
      (fun x hx => (mem_filter.1 hx).2) hc
    have h3 : 3 * N / 4 ≤ (2 * S0 + 3) * c := by
      refine le_trans (by linarith) (le_trans hcov (mul_le_mul_of_nonneg_right ?_ hc0))
      rw [hw]; linarith
    have h4 : 2 * (2 * S0 + 3) * c ≤ (s + K) * c := by
      refine mul_le_mul_of_nonneg_right ?_ hc0
      have := le_max_right (2 / h) (2 * (2 * S0 + 3))
      rw [← hK] at this
      linarith
    have h5 : (C - ε) * N ≤ 1 * N := mul_le_mul_of_nonneg_right (by linarith) hNpos.le
    linarith
  · have hsS : 8 ≤ s := le_trans hS0 hbig
    have hn2 : 2 ≤ n := by
      by_contra hlt
      have hsub : Subsingleton (Equiv.Perm (Fin n)) := by
        have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.2 (by omega)
        infer_instance
      have hf : n.factorial = 1 := Nat.factorial_eq_one.2 (by omega)
      have hu : (univ : Finset (Equiv.Perm (Fin n))) = {1} :=
        eq_singleton_iff_unique_mem.2 ⟨mem_univ _, fun x _ => Subsingleton.elim _ _⟩
      have h1 : μ = (hits 1 : ℝ) := by
        rw [hμ, hu, sum_singleton, hN, hf, Nat.cast_one, div_one]
      have h2 : s = 0 := by
        rw [hs, hu, sum_singleton, h1, sub_self]
        simp
      linarith
    have hμ' : μ = (P.card : ℝ) / n := by
      rw [hμ, sum_congr rfl fun σ _ => by rw [hhits σ]]
      exact mean_eq n (by omega) P
    obtain ⟨a, har, hac, ha2, haY⟩ := mask_data n (by omega) P μ hμ'
    have haY' : ∀ σ, Y a σ = (hits σ : ℝ) - μ := fun σ => by rw [haY, hhits]
    have hY2 : ∑ σ, (Y a σ)^2 = Fintype.card (Equiv.Perm (Fin n)) * s^2 := by
      rw [hcardN, ← hs2]
      exact sum_congr rfl fun σ _ => by rw [haY']
    have h1 := hclt n a s hn2 hbig har hac ha2 hY2
    rw [hcardN, le_div_iff₀ hNpos] at h1
    set W := univ.filter (fun σ : Equiv.Perm (Fin n) => |Y a σ| < h * s) with hW
    have hcov := pair_cover univ W hits μ (h * s) (mul_nonneg hhpos.le hs0) c (subset_univ _)
      (fun x hx => by rw [← haY']; exact (mem_filter.1 hx).2) hc
    rw [← hC] at h1
    have h2 : C - h / 2 ≤ C * Real.exp (-h^2/2) := by
      have e1 := Real.add_one_le_exp (-h^2/2)
      have e2 := mul_le_mul_of_nonneg_left e1 hC0
      have e3 : C * h^2 ≤ h := by
        have : h^2 ≤ h := by nlinarith
        have := mul_le_mul hC1 this (sq_nonneg _) zero_le_one
        linarith
      nlinarith
    have h3 : h * (C - ε) * N ≤ (h * C * Real.exp (-h^2/2) - h * ε / 2) * N := by
      refine mul_le_mul_of_nonneg_right ?_ hNpos.le
      have := mul_le_mul_of_nonneg_left h2 hhpos.le
      have : h * h ≤ h * ε := mul_le_mul_of_nonneg_left hhε hhpos.le
      nlinarith
    have h4 : (h * s + 2) * c ≤ h * ((s + K) * c) := by
      have hKh : 2 ≤ h * K := by
        have := le_max_left (2 / h) (2 * (2 * S0 + 3))
        rw [← hK, div_le_iff₀ hhpos] at this
        linarith
      have : h * s + 2 ≤ h * (s + K) := by rw [mul_add]; linarith
      have := mul_le_mul_of_nonneg_right this hc0
      linarith
    have h5 : h * ((C - ε) * N) ≤ h * ((s + K) * c) := by
      rw [← mul_assoc]
      exact le_trans h3 (le_trans h1 (le_trans hcov h4))
    exact le_of_mul_le_mul_left h5 hhpos

lemma final (ε : ℝ) (hε : 0 < ε) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ) (P : Finset (Fin n × Fin n)),
    ∃ j : ℕ, j ≤ n ∧
      (Real.sqrt (2 / Real.pi) - ε) * (n.factorial : ℝ) ≤
        (Real.sqrt ((∑ σ : Equiv.Perm (Fin n),
          (((univ.filter (fun i => (i, σ i) ∈ P)).card : ℝ)
            - (∑ τ : Equiv.Perm (Fin n), ((univ.filter (fun i => (i, τ i) ∈ P)).card : ℝ))
              / (n.factorial : ℝ))^2) / (n.factorial : ℝ)) + K) *
        ((univ.filter (fun σ : Equiv.Perm (Fin n) =>
          j ≤ (univ.filter (fun i => (i, σ i) ∈ P)).card ∧
            (univ.filter (fun i => (i, σ i) ∈ P)).card ≤ j+1)).card : ℝ) ∧
      ∀ F : Finset (Finset (Fin n × Fin n)),
        (∀ X ∈ F, ∃ σ : Equiv.Perm (Fin n), ∀ i j, (i,j) ∈ X ↔ σ i = j) →
        (∀ X ∈ F, ∀ Y ∈ F,
          (((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P)) ∈ F ∧ (((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)) ∈ F) →
        (F.filter (fun X => j ≤ (X ∩ P).card ∧ (X ∩ P).card ≤ j+1)).card ≤
          (n/2).choose ((n/2)/2) := by
  obtain ⟨K, hK, h⟩ := main_bound ε hε
  refine ⟨K, hK, fun n P => ?_⟩
  have key := h n P (fun σ => (univ.filter (fun i => (i, σ i) ∈ P)).card) _ _
    (fun _ => rfl) rfl rfl
  have hle : ∀ σ : Equiv.Perm (Fin n), (univ.filter (fun i => (i, σ i) ∈ P)).card ≤ n := by
    intro σ
    refine le_trans (card_le_univ _) ?_
    simp
  obtain ⟨j, hj, hmax⟩ := exists_max_image (range (n+1))
    (fun j => (univ.filter (fun σ : Equiv.Perm (Fin n) =>
      j ≤ (univ.filter (fun i => (i, σ i) ∈ P)).card ∧
        (univ.filter (fun i => (i, σ i) ∈ P)).card ≤ j+1)).card)
    ⟨0, by simp⟩
  have hjn : j ≤ n := by
    rw [mem_range] at hj; omega
  refine ⟨j, hjn, ?_, ?_⟩
  · refine key _ (fun k => ?_)
    by_cases hk : k ≤ n
    · exact hmax k (mem_range.2 (by omega))
    · rw [card_eq_zero.2]
      · exact Nat.zero_le _
      · refine filter_eq_empty_iff.2 (fun σ _ hc => ?_)
        have := hle σ
        omega
  · intro F h1 h2
    exact piece_bound P F h1 h2 j

end PEqualNP.Outside.L_pcx_539

theorem PEqualNP.Outside.L_pcx_539 :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 ≤ K ∧ ∀ n : Nat,
  let V := Fin n
  let Cell := V × V
  ∀ P : Finset Cell,
    let hits := fun σ : Equiv.Perm V =>
      (Finset.univ.filter (fun i : V => (i,σ i) ∈ P)).card
    let mean : ℝ := (Finset.univ.sum (fun σ => (hits σ : ℝ))) / (n.factorial : ℝ)
    let sd := Real.sqrt ((Finset.univ.sum (fun σ => ((hits σ : ℝ) - mean)^2)) /
      (n.factorial : ℝ))
    let legal := fun (X : Finset Cell) =>
      ∃ σ : Equiv.Perm V, ∀ i j, (i,j) ∈ X ↔ σ i = j
    let piece := fun (F : Finset (Finset Cell)) =>
      (∀ X ∈ F, legal X) ∧ ∀ X ∈ F, ∀ Y ∈ F,
        (((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P)) ∈ F ∧
        (((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)) ∈ F
    ∃ j : Nat, j ≤ n ∧
      (Real.sqrt (2 / Real.pi) - ε) * (n.factorial : ℝ) ≤ (sd + K) *
        ((Finset.univ.filter (fun σ => j ≤ hits σ ∧ hits σ ≤ j+1)).card : ℝ) ∧
      ∀ F : Finset (Finset Cell), piece F →
        (F.filter (fun X => j ≤ (X ∩ P).card ∧ (X ∩ P).card ≤ j+1)).card ≤
          (n/2).choose ((n/2)/2) := by
  intro ε hε
  obtain ⟨K, hK, h⟩ := PEqualNP.Outside.L_pcx_539.final ε hε
  refine ⟨K, hK, fun n => ?_⟩
  intro V Cell P hits mean sd legal piece
  obtain ⟨j, hjn, h1, h2⟩ := h n P
  refine ⟨j, hjn, ?_, ?_⟩
  · convert h1
  · intro F hF
    have h3 := h2 F (fun X hX => hF.1 X hX) (fun X hX Y hY => by convert hF.2 X hX Y hY)
    convert h3

import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1742

theorem per_pos {n : ℕ} (σ : Equiv.Perm (Fin n)) (z : Fin n) :
    0 < Function.minimalPeriod (⇑σ) z := by
  have h1 : 0 < orderOf σ := orderOf_pos σ
  refine Function.IsPeriodicPt.minimalPeriod_pos h1 ?_
  show (⇑σ)^[orderOf σ] z = z
  rw [Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one]
  rfl

theorem it_per {n : ℕ} (σ : Equiv.Perm (Fin n)) (z : Fin n) (a : ℕ) :
    (⇑σ)^[a * Function.minimalPeriod (⇑σ) z] z = z := by
  have h := @Function.iterate_mod_minimalPeriod_eq _ (⇑σ) z (a * Function.minimalPeriod (⇑σ) z)
  rw [Nat.mul_mod_left] at h
  exact h.symm

theorem it_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) (z : Fin n) (a b : ℕ)
    (h : (⇑σ)^[a] z = (⇑σ)^[b] z) :
    a % Function.minimalPeriod (⇑σ) z = b % Function.minimalPeriod (⇑σ) z := by
  have hp := per_pos σ z
  have h2 : (⇑σ)^[a % Function.minimalPeriod (⇑σ) z] z = (⇑σ)^[b % Function.minimalPeriod (⇑σ) z] z := by
    rw [Function.iterate_mod_minimalPeriod_eq, Function.iterate_mod_minimalPeriod_eq]
    exact h
  exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (Nat.mod_lt _ hp) (Nat.mod_lt _ hp)).1 h2

theorem it_of_mod {n : ℕ} (σ : Equiv.Perm (Fin n)) (z : Fin n) (a b : ℕ)
    (h : a % Function.minimalPeriod (⇑σ) z = b % Function.minimalPeriod (⇑σ) z) :
    (⇑σ)^[a] z = (⇑σ)^[b] z := by
  have h1 := @Function.iterate_mod_minimalPeriod_eq _ (⇑σ) z a
  have h2 := @Function.iterate_mod_minimalPeriod_eq _ (⇑σ) z b
  rw [← h1, ← h2, h]

theorem it_comm {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : ℕ) (z : Fin n) :
    (⇑σ)^[i] ((⇑σ)^[j] z) = (⇑σ)^[j] ((⇑σ)^[i] z) := by
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm]

theorem orb_back {n : ℕ} (σ : Equiv.Perm (Fin n)) (z : Fin n) (a b : ℕ) :
    ∃ c, (⇑σ)^[b] z = (⇑σ)^[c] ((⇑σ)^[a] z) := by
  have hp := per_pos σ z
  have ha : a ≤ a * Function.minimalPeriod (⇑σ) z := Nat.le_mul_of_pos_right a hp
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ha
  refine ⟨b + d, ?_⟩
  rw [← Function.iterate_add_apply, add_assoc, add_comm d a, ← hd, Function.iterate_add_apply, it_per]

theorem pred_ex {n : ℕ} (σ : Equiv.Perm (Fin n)) (z : Fin n) (i : ℕ) :
    ∃ c, σ ((⇑σ)^[c] z) = (⇑σ)^[i] z := by
  have hp := per_pos σ z
  refine ⟨i + (Function.minimalPeriod (⇑σ) z - 1), ?_⟩
  rw [← Function.iterate_succ_apply' (⇑σ)]
  have e : (i + (Function.minimalPeriod (⇑σ) z - 1)).succ = i + Function.minimalPeriod (⇑σ) z := by omega
  rw [e, Function.iterate_add_apply, Function.iterate_minimalPeriod]

theorem good_dich {n : ℕ} (σ π : Equiv.Perm (Fin n)) (hπ : ∀ i, π i = i ∨ π i = σ i) (z : Fin n) :
    (∀ i, π ((⇑σ)^[i] z) = (⇑σ)^[i] z) ∨ (∀ i, π ((⇑σ)^[i] z) = σ ((⇑σ)^[i] z)) := by
  by_cases h : ∀ i, π ((⇑σ)^[i] z) = (⇑σ)^[i] z
  · exact Or.inl h
  · right
    simp only [not_forall] at h
    obtain ⟨a, ha⟩ := h
    have key : ∀ c, π ((⇑σ)^[c] ((⇑σ)^[a] z)) = σ ((⇑σ)^[c] ((⇑σ)^[a] z)) ∧
        σ ((⇑σ)^[c] ((⇑σ)^[a] z)) ≠ (⇑σ)^[c] ((⇑σ)^[a] z) := by
      intro c
      induction c with
      | zero =>
        show π ((⇑σ)^[a] z) = σ ((⇑σ)^[a] z) ∧ σ ((⇑σ)^[a] z) ≠ (⇑σ)^[a] z
        rcases hπ ((⇑σ)^[a] z) with h0 | h0
        · exact absurd h0 ha
        · exact ⟨h0, fun e => ha (h0.trans e)⟩
      | succ c ih =>
        have hs : (⇑σ)^[c+1] ((⇑σ)^[a] z) = σ ((⇑σ)^[c] ((⇑σ)^[a] z)) :=
          Function.iterate_succ_apply' _ _ _
        rw [hs]
        have hne : σ (σ ((⇑σ)^[c] ((⇑σ)^[a] z))) ≠ σ ((⇑σ)^[c] ((⇑σ)^[a] z)) :=
          fun e => ih.2 (σ.injective e)
        rcases hπ (σ ((⇑σ)^[c] ((⇑σ)^[a] z))) with h0 | h0
        · exfalso
          exact ih.2 (π.injective (h0.trans ih.1.symm))
        · exact ⟨h0, hne⟩
    intro i
    obtain ⟨c, hc⟩ := orb_back σ z a i
    rw [hc]
    exact (key c).1

theorem img_char {n : ℕ} (σ π : Equiv.Perm (Fin n)) (hπ : ∀ i, π i = i ∨ π i = σ i) (z : Fin n)
    (U : Finset (Fin n)) :
    (∀ i, (∃ u ∈ U, π u = (⇑σ)^[i] z) ↔ (⇑σ)^[i] z ∈ U) ∨
    (∀ i, (∃ u ∈ U, π u = (⇑σ)^[i] z) ↔
      ∃ a, (⇑σ)^[a] z ∈ U ∧ σ ((⇑σ)^[a] z) = (⇑σ)^[i] z) := by
  rcases good_dich σ π hπ z with h | h
  · left
    intro i
    constructor
    · rintro ⟨u, hu, e⟩
      have hh : u = (⇑σ)^[i] z := π.injective (e.trans (h i).symm)
      rw [← hh]
      exact hu
    · intro hi
      exact ⟨_, hi, h i⟩
  · right
    intro i
    constructor
    · rintro ⟨u, hu, e⟩
      obtain ⟨c, hc⟩ := pred_ex σ z i
      have hh : u = (⇑σ)^[c] z := π.injective (e.trans (hc.symm.trans (h c).symm))
      exact ⟨c, hh ▸ hu, hc⟩
    · rintro ⟨a, ha, e⟩
      exact ⟨_, ha, (h a).trans e⟩

theorem cyc_core {n : ℕ} (σ : Equiv.Perm (Fin n)) (z : Fin n) (k r t : ℕ) (m : Fin n → ℕ)
    (U : Finset (Fin n)) (hU : U.card = k) (hrt : r ≤ 4 * t)
    (h1 : ∀ y, σ y ≠ y → t ≤ m y)
    (h2 : ∀ i j, 0 < j → j < Function.minimalPeriod (⇑σ) z → j ≤ k →
      k ≤ j + (n - Function.minimalPeriod (⇑σ) z) →
      r ≤ m ((⇑σ)^[i] z) + m ((⇑σ)^[j] ((⇑σ)^[i] z)))
    (PI PS : Fin n → Prop)
    (hI : ∀ i, PI ((⇑σ)^[i] z) ↔ (⇑σ)^[i] z ∈ U)
    (hS : ∀ i, PS ((⇑σ)^[i] z) ↔ ∃ a, (⇑σ)^[a] z ∈ U ∧ σ ((⇑σ)^[a] z) = (⇑σ)^[i] z)
    (hne : ∃ i, (PI ((⇑σ)^[i] z) ∧ ¬ PS ((⇑σ)^[i] z)) ∨ (PS ((⇑σ)^[i] z) ∧ ¬ PI ((⇑σ)^[i] z))) :
    ∃ W : Finset (Fin n), (∀ x ∈ W, (PI x ∧ ¬ PS x) ∨ (PS x ∧ ¬ PI x)) ∧ r ≤ ∑ x ∈ W, m x := by
  classical
  have hp := per_pos σ z
  set p := Function.minimalPeriod (⇑σ) z with hpdef
  let Cf : Finset (Fin n) := (Finset.range p).image (fun i => (⇑σ)^[i] z)
  have hCf : ∀ y, y ∈ Cf ↔ ∃ i, (⇑σ)^[i] z = y := by
    intro y
    constructor
    · intro hy
      obtain ⟨i, _, hi⟩ := Finset.mem_image.1 hy
      exact ⟨i, hi⟩
    · rintro ⟨i, hi⟩
      refine Finset.mem_image.2 ⟨i % p, Finset.mem_range.2 (Nat.mod_lt _ hp), ?_⟩
      rw [← hi]
      exact Function.iterate_mod_minimalPeriod_eq
  have hCcard : Cf.card = p := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab
    have ha' : a < p := Finset.mem_range.1 ha
    have hb' : b < p := Finset.mem_range.1 hb
    exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod ha' hb').1 hab
  let A : Finset (Fin n) := U.filter (fun y => y ∈ Cf)
  let A' : Finset (Fin n) := A.image (fun y => σ y)
  have hA : ∀ y, y ∈ A ↔ y ∈ U ∧ ∃ i, (⇑σ)^[i] z = y := by
    intro y
    rw [Finset.mem_filter, hCf]
  have hA' : ∀ y, y ∈ A' ↔ ∃ a, (⇑σ)^[a] z ∈ U ∧ σ ((⇑σ)^[a] z) = y := by
    intro y
    constructor
    · intro hy
      obtain ⟨x, hx, hxy⟩ := Finset.mem_image.1 hy
      obtain ⟨hxU, a, ha⟩ := (hA x).1 hx
      refine ⟨a, ?_, ?_⟩
      · rw [ha]; exact hxU
      · rw [ha]; exact hxy
    · rintro ⟨a, ha, e⟩
      exact Finset.mem_image.2 ⟨_, (hA _).2 ⟨ha, a, rfl⟩, e⟩
  have hA'C : ∀ y, y ∈ A' → ∃ i, (⇑σ)^[i] z = y := by
    intro y hy
    obtain ⟨a, _, e⟩ := (hA' y).1 hy
    exact ⟨a + 1, (Function.iterate_succ_apply' _ _ _).trans e⟩
  have hD1 : ∀ y, y ∈ A \ A' → (PI y ∧ ¬ PS y) := by
    intro y hy
    obtain ⟨hyA, hyA'⟩ := Finset.mem_sdiff.1 hy
    obtain ⟨hyU, i, hi⟩ := (hA y).1 hyA
    subst hi
    exact ⟨(hI i).2 hyU, fun h => hyA' ((hA' _).2 ((hS i).1 h))⟩
  have hD2 : ∀ y, y ∈ A' \ A → (PS y ∧ ¬ PI y) := by
    intro y hy
    obtain ⟨hyA', hyA⟩ := Finset.mem_sdiff.1 hy
    obtain ⟨i, hi⟩ := hA'C y hyA'
    subst hi
    exact ⟨(hS i).2 ((hA' _).1 hyA'), fun h => hyA ((hA _).2 ⟨(hI i).1 h, i, rfl⟩)⟩
  have hcard : (A \ A').card = (A' \ A).card :=
    Finset.card_sdiff_comm (Finset.card_image_of_injective _ σ.injective).symm
  have hnon : ∃ y, y ∈ A \ A' ∨ y ∈ A' \ A := by
    obtain ⟨i, hi | hi⟩ := hne
    · refine ⟨_, Or.inl (Finset.mem_sdiff.2 ⟨(hA _).2 ⟨(hI i).1 hi.1, i, rfl⟩, fun h => hi.2 ((hS i).2 ((hA' _).1 h))⟩)⟩
    · refine ⟨_, Or.inr (Finset.mem_sdiff.2 ⟨(hA' _).2 ((hS i).1 hi.1), fun h => hi.2 ((hI i).2 ((hA _).1 h).1)⟩)⟩
  have hfix : σ z ≠ z := by
    intro hz
    have hall : ∀ i, (⇑σ)^[i] z = z := fun i => Function.iterate_fixed hz i
    obtain ⟨y, hy | hy⟩ := hnon
    · obtain ⟨hyA, hyA'⟩ := Finset.mem_sdiff.1 hy
      obtain ⟨hyU, i, hi⟩ := (hA y).1 hyA
      rw [hall i] at hi
      subst hi
      exact hyA' ((hA' _).2 ⟨0, hyU, hz⟩)
    · obtain ⟨hyA', hyA⟩ := Finset.mem_sdiff.1 hy
      obtain ⟨a, ha, e⟩ := (hA' y).1 hyA'
      rw [hall a] at ha e
      rw [hz] at e
      subst e
      exact hyA ((hA _).2 ⟨ha, 0, rfl⟩)
  have hmov : ∀ i, σ ((⇑σ)^[i] z) ≠ (⇑σ)^[i] z := by
    intro i e
    rw [← Function.iterate_succ_apply' (⇑σ), Function.iterate_succ_apply] at e
    exact hfix ((σ.injective.iterate i) e)
  have hmt : ∀ y, y ∈ A \ A' ∨ y ∈ A' \ A → t ≤ m y := by
    intro y hy
    have : ∃ i, (⇑σ)^[i] z = y := by
      rcases hy with hy | hy
      · exact ((hA y).1 (Finset.mem_sdiff.1 hy).1).2
      · exact hA'C y (Finset.mem_sdiff.1 hy).1
    obtain ⟨i, hi⟩ := this
    subst hi
    exact h1 _ (hmov i)
  by_cases hc : 2 ≤ (A \ A').card
  · refine ⟨(A \ A') ∪ (A' \ A), ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_union.1 hx with hx | hx
      · exact Or.inl (hD1 x hx)
      · exact Or.inr (hD2 x hx)
    · have hdis : Disjoint (A \ A') (A' \ A) := by
        rw [Finset.disjoint_left]
        intro x hx hx'
        exact (Finset.mem_sdiff.1 hx').2 (Finset.mem_sdiff.1 hx).1
      have hWc : 4 ≤ ((A \ A') ∪ (A' \ A)).card := by
        rw [Finset.card_union_of_disjoint hdis]
        omega
      have hsum := Finset.card_nsmul_le_sum ((A \ A') ∪ (A' \ A)) m t
        (fun x hx => hmt x (Finset.mem_union.1 hx))
      rw [smul_eq_mul] at hsum
      calc r ≤ 4 * t := hrt
        _ ≤ ((A \ A') ∪ (A' \ A)).card * t := Nat.mul_le_mul_right t hWc
        _ ≤ _ := hsum
  · have hc1 : (A \ A').card = 1 := by
      have : (A \ A').card ≠ 0 := by
        intro h0
        have h0' : (A' \ A).card = 0 := by rw [← hcard]; exact h0
        rw [Finset.card_eq_zero] at h0 h0'
        obtain ⟨y, hy | hy⟩ := hnon
        · rw [h0] at hy; exact absurd hy (Finset.notMem_empty y)
        · rw [h0'] at hy; exact absurd hy (Finset.notMem_empty y)
      omega
    have hc2 : (A' \ A).card = 1 := by rw [← hcard]; exact hc1
    obtain ⟨s, hs⟩ := Finset.card_eq_one.1 hc1
    obtain ⟨e, he⟩ := Finset.card_eq_one.1 hc2
    have hs' : s ∈ A \ A' := by rw [hs]; exact Finset.mem_singleton_self _
    have he' : e ∈ A' \ A := by rw [he]; exact Finset.mem_singleton_self _
    have hsA : s ∈ A := (Finset.mem_sdiff.1 hs').1
    have heA' : e ∈ A' := (Finset.mem_sdiff.1 he').1
    have heA : e ∉ A := (Finset.mem_sdiff.1 he').2
    have hidx : ∀ y : Fin n, ∃ i, y ∈ Cf → (⇑σ)^[i] z = y := by
      intro y
      by_cases hy : y ∈ Cf
      · obtain ⟨i, hi⟩ := (hCf y).1 hy
        exact ⟨i, fun _ => hi⟩
      · exact ⟨0, fun h => absurd h hy⟩
    choose idx hidx using hidx
    let g : Fin n → ZMod p := fun y => ((idx y : ℕ) : ZMod p)
    have hAC : ∀ a, a ∈ A → a ∈ Cf := fun a ha => (hCf a).2 ((hA a).1 ha).2
    have hg : ∀ a ∈ A, g (σ a) = g a + 1 := by
      intro a ha
      have haC := hAC a ha
      have hsC : σ a ∈ Cf := (hCf _).2 (hA'C _ (Finset.mem_image.2 ⟨a, ha, rfl⟩))
      have e1 : (⇑σ)^[idx (σ a)] z = (⇑σ)^[idx a + 1] z := by
        rw [hidx _ hsC, Function.iterate_succ_apply', hidx _ haC]
      have e2 := it_eq σ z _ _ e1
      have e3 : ((idx (σ a) : ℕ) : ZMod p) = ((idx a + 1 : ℕ) : ZMod p) :=
        (ZMod.natCast_eq_natCast_iff' _ _ _).2 e2
      show ((idx (σ a) : ℕ) : ZMod p) = ((idx a : ℕ) : ZMod p) + 1
      rw [e3]
      push_cast
      rfl
    have hS1 : ∑ y ∈ A', g y = ∑ a ∈ A, g a + (A.card : ZMod p) := by
      show ∑ y ∈ A.image (fun y => σ y), g y = _
      rw [Finset.sum_image (fun x _ y _ h => σ.injective h), Finset.sum_congr rfl hg,
        Finset.sum_add_distrib]
      simp
    have hX1 : A' \ (A ∩ A') = {e} := by
      rw [← he]
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      tauto
    have hX2 : A \ (A ∩ A') = {s} := by
      rw [← hs]
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      tauto
    have hS2 : ∑ y ∈ A', g y = g e + ∑ y ∈ A ∩ A', g y := by
      rw [← Finset.sum_sdiff (Finset.inter_subset_right : A ∩ A' ⊆ A'), hX1, Finset.sum_singleton]
    have hS3 : ∑ y ∈ A, g y = g s + ∑ y ∈ A ∩ A', g y := by
      rw [← Finset.sum_sdiff (Finset.inter_subset_left : A ∩ A' ⊆ A), hX2, Finset.sum_singleton]
    have hge : g e = g s + (A.card : ZMod p) := by
      linear_combination hS1 - hS2 + hS3
    have hge' : ((idx e : ℕ) : ZMod p) = ((idx s + A.card : ℕ) : ZMod p) := by
      push_cast
      exact hge
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).1 hge'
    have hit := it_of_mod σ z _ _ hmod
    have heC : e ∈ Cf := (hCf e).2 (hA'C e heA')
    have hsC : s ∈ Cf := hAC s hsA
    have hee : e = (⇑σ)^[A.card] ((⇑σ)^[idx s] z) := by
      rw [← Function.iterate_add_apply, add_comm, ← hit, hidx e heC]
    have hss : s = (⇑σ)^[idx s] z := (hidx s hsC).symm
    have hj0 : 0 < A.card := Finset.card_pos.2 ⟨s, hsA⟩
    have hj1 : A.card < p := by
      rw [← hCcard]
      exact Finset.card_lt_card (Finset.ssubset_def.2 ⟨hAC, fun h => heA (h heC)⟩)
    have hj2 : A.card ≤ k := by
      rw [← hU]
      exact Finset.card_le_card (Finset.filter_subset _ _)
    have hj3 : k ≤ A.card + (n - p) := by
      have hsub : U ⊆ A ∪ Cfᶜ := by
        intro x hx
        by_cases hxC : x ∈ Cf
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hx, hxC⟩)
        · exact Finset.mem_union_right _ (Finset.mem_compl.2 hxC)
      have h3 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      rw [Finset.card_compl, Fintype.card_fin, hCcard, hU] at h3
      exact h3
    have hfin := h2 (idx s) A.card hj0 hj1 hj2 hj3
    rw [← hee, ← hss] at hfin
    have hse : s ≠ e := fun h => heA (h ▸ hsA)
    refine ⟨{s, e}, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.1 hx with hx | hx
      · rw [hx]; exact Or.inl (hD1 s hs')
      · rw [Finset.mem_singleton.1 hx]; exact Or.inr (hD2 e he')
    · rw [Finset.sum_pair hse]
      exact hfin

theorem per_one {n : ℕ} (σ : Equiv.Perm (Fin n)) (z : Fin n) :
    Function.minimalPeriod (⇑σ) z = 1 ↔ σ z = z := by
  constructor
  · intro h
    have h1 := @Function.iterate_minimalPeriod _ (⇑σ) z
    rw [h] at h1
    exact h1
  · intro h
    have h1 := Function.IsPeriodicPt.minimalPeriod_le (f := ⇑σ) (x := z) (n := 1) Nat.one_pos h
    have h2 := per_pos σ z
    omega

theorem mov {n : ℕ} (σ : Equiv.Perm (Fin n)) (z : Fin n) (h : σ z ≠ z) (i : ℕ) :
    σ ((⇑σ)^[i] z) ≠ (⇑σ)^[i] z := by
  intro e
  rw [← Function.iterate_succ_apply' (⇑σ), Function.iterate_succ_apply] at e
  exact h ((σ.injective.iterate i) e)

theorem orb_fin {n : ℕ} (σ : Equiv.Perm (Fin n)) (z : Fin n) :
    ∃ Cf : Finset (Fin n), (∀ y, y ∈ Cf ↔ ∃ i, (⇑σ)^[i] z = y) ∧
      Cf.card = Function.minimalPeriod (⇑σ) z := by
  classical
  have hp := per_pos σ z
  refine ⟨(Finset.range (Function.minimalPeriod (⇑σ) z)).image (fun i => (⇑σ)^[i] z), ?_, ?_⟩
  · intro y
    constructor
    · intro hy
      obtain ⟨i, _, hi⟩ := Finset.mem_image.1 hy
      exact ⟨i, hi⟩
    · rintro ⟨i, hi⟩
      refine Finset.mem_image.2 ⟨i % Function.minimalPeriod (⇑σ) z, Finset.mem_range.2 (Nat.mod_lt _ hp), ?_⟩
      rw [← hi]
      exact Function.iterate_mod_minimalPeriod_eq
  · rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab
    have ha' : a < Function.minimalPeriod (⇑σ) z := Finset.mem_range.1 ha
    have hb' : b < Function.minimalPeriod (⇑σ) z := Finset.mem_range.1 hb
    exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod ha' hb').1 hab

theorem orb_card {n : ℕ} (σ : Equiv.Perm (Fin n)) (z : Fin n) (B : Finset (Fin n))
    (hB : ∀ y, y ∈ B ↔ ∃ i, (⇑σ)^[i] z = y) : B.card = Function.minimalPeriod (⇑σ) z := by
  obtain ⟨Cf, h1, h2⟩ := orb_fin σ z
  have : B = Cf := by
    ext y
    rw [hB, h1]
  rw [this, h2]

theorem orb_same {n : ℕ} (σ : Equiv.Perm (Fin n)) (z : Fin n) (B : Finset (Fin n))
    (hB : ∀ y, y ∈ B ↔ ∃ i, (⇑σ)^[i] z = y) (x : Fin n) (hx : x ∈ B) :
    ∀ y, y ∈ B ↔ ∃ i, (⇑σ)^[i] x = y := by
  obtain ⟨a, ha⟩ := (hB x).1 hx
  subst ha
  intro y
  rw [hB]
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨c, hc⟩ := orb_back σ z a b
    exact ⟨c, hc.symm.trans hb⟩
  · rintro ⟨i, hi⟩
    exact ⟨i + a, (Function.iterate_add_apply _ _ _ _).trans hi⟩

theorem orb_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) (B1 B2 : Finset (Fin n))
    (h1 : ∃ z, ∀ y, y ∈ B1 ↔ ∃ i, (⇑σ)^[i] z = y)
    (h2 : ∃ z, ∀ y, y ∈ B2 ↔ ∃ i, (⇑σ)^[i] z = y) (x : Fin n) (hx1 : x ∈ B1) (hx2 : x ∈ B2) :
    B1 = B2 := by
  obtain ⟨z1, hz1⟩ := h1
  obtain ⟨z2, hz2⟩ := h2
  ext y
  rw [orb_same σ z1 B1 hz1 x hx1 y, orb_same σ z2 B2 hz2 x hx2 y]

theorem core {n : ℕ} (σ : Equiv.Perm (Fin n)) (k r t : ℕ) (m : Fin n → ℕ) (hrt : r ≤ 4 * t)
    (h1 : ∀ y, σ y ≠ y → t ≤ m y)
    (h2 : ∀ z i j, 0 < j → j < Function.minimalPeriod (⇑σ) z → j ≤ k →
      k ≤ j + (n - Function.minimalPeriod (⇑σ) z) →
      r ≤ m ((⇑σ)^[i] z) + m ((⇑σ)^[j] ((⇑σ)^[i] z)))
    (U : Finset (Fin n)) (hU : U.card = k) (π ρ : Equiv.Perm (Fin n))
    (hπ : ∀ i, π i = i ∨ π i = σ i) (hρ : ∀ i, ρ i = i ∨ ρ i = σ i)
    (w : Fin n) (hw1 : ∃ u ∈ U, π u = w) (hw2 : ¬ ∃ u ∈ U, ρ u = w) :
    ∃ W : Finset (Fin n), (∀ x ∈ W, ((∃ u ∈ U, π u = x) ∧ ¬ (∃ u ∈ U, ρ u = x)) ∨
      ((∃ u ∈ U, ρ u = x) ∧ ¬ (∃ u ∈ U, π u = x))) ∧ r ≤ ∑ x ∈ W, m x := by
  rcases img_char σ π hπ w U with a | a <;> rcases img_char σ ρ hρ w U with b | b
  · exact absurd ((b 0).2 ((a 0).1 hw1)) hw2
  · exact cyc_core σ w k r t m U hU hrt h1 (h2 w) (fun x => ∃ u ∈ U, π u = x)
      (fun x => ∃ u ∈ U, ρ u = x) a b ⟨0, Or.inl ⟨hw1, hw2⟩⟩
  · obtain ⟨W, hW, hs⟩ := cyc_core σ w k r t m U hU hrt h1 (h2 w) (fun x => ∃ u ∈ U, ρ u = x)
      (fun x => ∃ u ∈ U, π u = x) b a ⟨0, Or.inr ⟨hw1, hw2⟩⟩
    exact ⟨W, fun x hx => (hW x hx).symm, hs⟩
  · exact absurd ((b 0).2 ((a 0).1 hw1)) hw2

theorem edge_real {n : ℕ} (σ : Equiv.Perm (Fin n)) (z : Fin n) (k i j : ℕ)
    (hj0 : 0 < j) (hj1 : j < Function.minimalPeriod (⇑σ) z) (hj2 : j ≤ k)
    (hj3 : k ≤ j + (n - Function.minimalPeriod (⇑σ) z)) :
    ∃ (U : Finset (Fin n)) (ρ : Equiv.Perm (Fin n)), U.card = k ∧ (∀ y, ρ y = y ∨ ρ y = σ y) ∧
      ((⇑σ)^[i] z ∈ U ∧ ∀ u ∈ U, ρ u ≠ (⇑σ)^[i] z) ∧
      (∀ y, (y ∈ U ∧ ¬ ∃ u ∈ U, ρ u = y) ∨ ((∃ u ∈ U, ρ u = y) ∧ y ∉ U) →
        y = (⇑σ)^[i] z ∨ y = (⇑σ)^[j] ((⇑σ)^[i] z)) := by
  classical
  obtain ⟨Cf, hCf, hCcard⟩ := orb_fin σ z
  let A : Finset (Fin n) := (Finset.range j).image (fun a => (⇑σ)^[a] ((⇑σ)^[i] z))
  have hinj : ∀ a b, a < Function.minimalPeriod (⇑σ) z → b < Function.minimalPeriod (⇑σ) z →
      (⇑σ)^[a] ((⇑σ)^[i] z) = (⇑σ)^[b] ((⇑σ)^[i] z) → a = b := by
    intro a b ha hb h
    rw [it_comm σ a i z, it_comm σ b i z] at h
    exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod ha hb).1 ((σ.injective.iterate i) h)
  have hAcard : A.card = j := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab
    have ha' : a < j := Finset.mem_range.1 ha
    have hb' : b < j := Finset.mem_range.1 hb
    exact hinj a b (by omega) (by omega) hab
  have hitC : ∀ a, (⇑σ)^[a] ((⇑σ)^[i] z) ∈ Cf := fun a =>
    (hCf _).2 ⟨a + i, Function.iterate_add_apply _ _ _ _⟩
  have hAm : ∀ y, y ∈ A ↔ ∃ a, a < j ∧ (⇑σ)^[a] ((⇑σ)^[i] z) = y := by
    intro y
    constructor
    · intro hy
      obtain ⟨a, ha, e⟩ := Finset.mem_image.1 hy
      exact ⟨a, Finset.mem_range.1 ha, e⟩
    · rintro ⟨a, ha, e⟩
      exact Finset.mem_image.2 ⟨a, Finset.mem_range.2 ha, e⟩
  have hAC : ∀ y, y ∈ A → y ∈ Cf := by
    intro y hy
    obtain ⟨a, _, e⟩ := (hAm y).1 hy
    rw [← e]
    exact hitC a
  have hcc : k - j ≤ (Cfᶜ).card := by
    rw [Finset.card_compl, Fintype.card_fin, hCcard]
    omega
  obtain ⟨R, hR, hRc⟩ := Finset.exists_subset_card_eq hcc
  have hRC : ∀ y, y ∈ R → y ∉ Cf := fun y hy => Finset.mem_compl.1 (hR hy)
  have hdis : Disjoint A R := by
    rw [Finset.disjoint_left]
    intro y hyA hyR
    exact hRC y hyR (hAC y hyA)
  have hcl : ∀ y, y ∈ Cf → σ y ∈ Cf := by
    intro y hy
    obtain ⟨a, ha⟩ := (hCf y).1 hy
    exact (hCf _).2 ⟨a + 1, by rw [Function.iterate_succ_apply', ha]⟩
  let φ : Fin n → Fin n := fun y => if y ∈ Cf then σ y else y
  have hφ1 : ∀ y, y ∈ Cf → φ y = σ y := fun y hy => by simp [φ, hy]
  have hφ2 : ∀ y, y ∉ Cf → φ y = y := fun y hy => by simp [φ, hy]
  have hφinj : Function.Injective φ := by
    intro a b h
    by_cases ha : a ∈ Cf
    · by_cases hb : b ∈ Cf
      · rw [hφ1 a ha, hφ1 b hb] at h
        exact σ.injective h
      · rw [hφ1 a ha, hφ2 b hb] at h
        exact absurd (h ▸ hcl a ha) hb
    · by_cases hb : b ∈ Cf
      · rw [hφ2 a ha, hφ1 b hb] at h
        exact absurd (h ▸ hcl b hb) ha
      · rw [hφ2 a ha, hφ2 b hb] at h
        exact h
  let ρ : Equiv.Perm (Fin n) := Equiv.ofBijective φ (Finite.injective_iff_bijective.1 hφinj)
  have hρ1 : ∀ y, y ∈ Cf → ρ y = σ y := hφ1
  have hρ2 : ∀ y, y ∉ Cf → ρ y = y := hφ2
  have hxA : (⇑σ)^[i] z ∈ A := (hAm _).2 ⟨0, hj0, rfl⟩
  refine ⟨A ∪ R, ρ, ?_, ?_, ⟨Finset.mem_union_left _ hxA, ?_⟩, ?_⟩
  · rw [Finset.card_union_of_disjoint hdis, hAcard, hRc]
    omega
  · intro y
    by_cases hy : y ∈ Cf
    · exact Or.inr (hρ1 y hy)
    · exact Or.inl (hρ2 y hy)
  · intro u hu e
    rcases Finset.mem_union.1 hu with hu | hu
    · obtain ⟨a, ha, ea⟩ := (hAm u).1 hu
      rw [hρ1 u (hAC u hu), ← ea, ← Function.iterate_succ_apply' (⇑σ)] at e
      have := hinj (a + 1) 0 (by omega) (by omega) e
      omega
    · rw [hρ2 u (hRC u hu)] at e
      rw [e] at hu
      exact hRC _ hu (hAC _ hxA)
  · intro y hy
    rcases hy with ⟨hyU, hn⟩ | ⟨⟨u, hu, e⟩, hyU⟩
    · rcases Finset.mem_union.1 hyU with hyA | hyR
      · obtain ⟨a, ha, ea⟩ := (hAm y).1 hyA
        rcases Nat.eq_zero_or_pos a with h0 | h0
        · left
          rw [← ea, h0]
          rfl
        · exfalso
          apply hn
          obtain ⟨b, hb⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
          have hbA : (⇑σ)^[b] ((⇑σ)^[i] z) ∈ A := (hAm _).2 ⟨b, by omega, rfl⟩
          refine ⟨_, Finset.mem_union_left _ hbA, ?_⟩
          rw [hρ1 _ (hAC _ hbA), ← Function.iterate_succ_apply' (⇑σ), ← ea, hb]
      · exact absurd ⟨y, hyU, hρ2 y (hRC y hyR)⟩ hn
    · rcases Finset.mem_union.1 hu with huA | huR
      · obtain ⟨a, ha, ea⟩ := (hAm u).1 huA
        rw [hρ1 u (hAC u huA), ← ea, ← Function.iterate_succ_apply' (⇑σ)] at e
        by_cases haj : a + 1 < j
        · exact absurd (Finset.mem_union_left _ ((hAm y).2 ⟨a + 1, haj, e⟩)) hyU
        · right
          have hj' : a + 1 = j := by omega
          rw [← e]
          exact congrArg (fun t => (⇑σ)^[t] ((⇑σ)^[i] z)) hj'
      · rw [hρ2 u (hRC u huR)] at e
        exact absurd (e ▸ hu) hyU

theorem block_lb {n : ℕ} (σ : Equiv.Perm (Fin n)) (z : Fin n) (k r a : ℕ) (m : Fin n → ℕ)
    (hk : 0 < k) (hkn : k < n)
    (B : Finset (Fin n)) (hB : ∀ y, y ∈ B ↔ ∃ i, (⇑σ)^[i] z = y) (hB2 : 1 < B.card)
    (hedge : ∀ i j, 0 < j → j < B.card → j ≤ k → k ≤ j + (n - B.card) →
      r ≤ m ((⇑σ)^[i] z) + m ((⇑σ)^[j] ((⇑σ)^[i] z)))
    (hα : ∀ I : Finset (Fin n), I ⊆ B → (∀ x ∈ I, ∀ j ∈ Finset.range B.card,
      (0 < j ∧ j < B.card ∧ j ≤ k ∧ k ≤ j + (n - B.card)) → (⇑σ)^[j] x ∉ I) → I.card ≤ a) :
    (r/2) * B.card + (r % 2) * (B.card - a) ≤ ∑ x ∈ B, m x := by
  classical
  have hBn : B.card ≤ n := by
    have := Finset.card_le_univ B
    rwa [Fintype.card_fin] at this
  obtain ⟨j0, hj0⟩ : ∃ j, 0 < j ∧ j < B.card ∧ j ≤ k ∧ k ≤ j + (n - B.card) :=
    ⟨min k (B.card - 1), by omega⟩
  have hφB : ∀ x ∈ B, (⇑σ)^[j0] x ∈ B := by
    intro x hx
    obtain ⟨i, hi⟩ := (hB x).1 hx
    exact (hB _).2 ⟨j0 + i, by rw [Function.iterate_add_apply, hi]⟩
  have himg : B.image ((⇑σ)^[j0]) = B := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x, hx, e⟩ := Finset.mem_image.1 hy
      rw [← e]
      exact hφB x hx
    · rw [Finset.card_image_of_injective _ (σ.injective.iterate j0)]
  have hshift : ∀ g : Fin n → ℕ, ∑ x ∈ B, g ((⇑σ)^[j0] x) = ∑ x ∈ B, g x := by
    intro g
    have h := Finset.sum_image (s := B) (g := (⇑σ)^[j0]) (f := g)
      (fun x _ y _ h => (σ.injective.iterate j0) h)
    rw [himg] at h
    exact h.symm
  have hpt : ∀ x ∈ B, r ≤ m x + m ((⇑σ)^[j0] x) := by
    intro x hx
    obtain ⟨i, hi⟩ := (hB x).1 hx
    subst hi
    exact hedge i j0 hj0.1 hj0.2.1 hj0.2.2.1 hj0.2.2.2
  rcases Nat.mod_two_eq_zero_or_one r with he | he
  · have h2 := Finset.card_nsmul_le_sum B (fun x => m x + m ((⇑σ)^[j0] x)) r hpt
    rw [smul_eq_mul, Finset.sum_add_distrib, hshift m] at h2
    rw [he, zero_mul, add_zero]
    obtain ⟨q, hq⟩ : ∃ q, r = 2 * q := ⟨r / 2, by omega⟩
    subst hq
    have e1 : 2 * q / 2 = q := by omega
    rw [e1]
    have e2 : B.card * (2 * q) = 2 * (q * B.card) := by ring
    rw [e2] at h2
    omega
  · obtain ⟨q, hq⟩ : ∃ q, r = 2 * q + 1 := ⟨r / 2, by omega⟩
    subst hq
    have e1 : (2 * q + 1) / 2 = q := by omega
    rw [e1, he, one_mul]
    let I : Finset (Fin n) := B.filter (fun x => m x ≤ q)
    have hI : I.card ≤ a := by
      apply hα I (Finset.filter_subset _ _)
      intro x hx j hj hall hjI
      obtain ⟨hxB, hxq⟩ := Finset.mem_filter.1 hx
      obtain ⟨_, hxq'⟩ := Finset.mem_filter.1 hjI
      obtain ⟨i, hi⟩ := (hB x).1 hxB
      subst hi
      have := hedge i j hall.1 hall.2.1 hall.2.2.1 hall.2.2.2
      omega
    have hpt2 : ∀ x ∈ B, 2 * q + 2 ≤ (m x + m ((⇑σ)^[j0] x)) +
        ((if m x ≤ q then 1 else 0) + (if m ((⇑σ)^[j0] x) ≤ q then 1 else 0)) := by
      intro x hx
      have h := hpt x hx
      split_ifs <;> omega
    have h2 := Finset.card_nsmul_le_sum B _ (2 * q + 2) hpt2
    have hIc : ∑ x ∈ B, (if m x ≤ q then 1 else 0) = I.card := (Finset.card_filter _ _).symm
    have hIc2 : ∑ x ∈ B, (if m ((⇑σ)^[j0] x) ≤ q then 1 else 0) = I.card :=
      (hshift (fun x => if m x ≤ q then 1 else 0)).trans hIc
    have hs1 : ∑ x ∈ B, ((m x + m ((⇑σ)^[j0] x)) +
        ((if m x ≤ q then 1 else 0) + (if m ((⇑σ)^[j0] x) ≤ q then 1 else 0))) =
        (∑ x ∈ B, m x + ∑ x ∈ B, m x) + (I.card + I.card) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        hshift m, hIc, hIc2]
    rw [smul_eq_mul, hs1] at h2
    have e2 : B.card * (2 * q + 2) = 2 * (q * B.card) + 2 * B.card := by ring
    rw [e2] at h2
    have hIB : I.card ≤ B.card := Finset.card_le_card (Finset.filter_subset _ _)
    clear_value I
    omega

theorem blocks_sum {n : ℕ} (σ : Equiv.Perm (Fin n)) (Bs : Finset (Finset (Fin n)))
    (hBs : ∀ B ∈ Bs, ∃ z, ∀ y, y ∈ B ↔ ∃ i, (⇑σ)^[i] z = y) (m : Fin n → ℕ) :
    ∑ B ∈ Bs, ∑ x ∈ B, m x ≤ ∑ x, m x ∧
    ((∀ x, m x ≠ 0 → ∃ B ∈ Bs, x ∈ B) → ∑ B ∈ Bs, ∑ x ∈ B, m x = ∑ x, m x) := by
  classical
  have hdis : (↑Bs : Set (Finset (Fin n))).PairwiseDisjoint (fun B => B) := by
    intro B1 h1 B2 h2 hne
    show Disjoint B1 B2
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact hne (orb_eq σ B1 B2 (hBs B1 h1) (hBs B2 h2) x hx1 hx2)
  have e := Finset.sum_biUnion (f := m) hdis
  constructor
  · rw [← e]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  · intro h
    rw [← e]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ hx
    by_contra h0
    obtain ⟨B, hB, hxB⟩ := h x h0
    exact hx (Finset.mem_biUnion.2 ⟨B, hB, hxB⟩)

theorem listing {n : ℕ} (m : Fin n → ℕ) (N : ℕ) (hN : N = ∑ x, m x) :
    ∃ c : Fin N → Fin n, ∀ x, m x ≤ (Finset.univ.filter (fun j => c j = x)).card := by
  classical
  subst hN
  refine ⟨fun j => (finSigmaFinEquiv.symm j).1, fun x => ?_⟩
  have h1 : (Finset.univ.image (fun i : Fin (m x) =>
      finSigmaFinEquiv (⟨x, i⟩ : (i : Fin n) × Fin (m i)))).card = m x := by
    rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
    intro a b h
    have h' := finSigmaFinEquiv.injective h
    simpa using h'
  rw [← h1]
  apply Finset.card_le_card
  intro j hj
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hj
  simp

theorem par_diff {α : Type} (d : DecidableEq α) (S T Q : Finset α)
    (h : (S ∩ Q).card % 2 ≠ (T ∩ Q).card % 2) :
    ∃ x ∈ Q, (x ∈ S ∧ x ∉ T) ∨ (x ∈ T ∧ x ∉ S) := by
  by_contra hc
  apply h
  have : S ∩ Q = T ∩ Q := by
    ext x
    simp only [Finset.mem_inter]
    constructor
    · rintro ⟨hs, hq⟩
      refine ⟨?_, hq⟩
      by_contra ht
      exact hc ⟨x, hq, Or.inl ⟨hs, ht⟩⟩
    · rintro ⟨ht, hq⟩
      refine ⟨?_, hq⟩
      by_contra hs
      exact hc ⟨x, hq, Or.inr ⟨ht, hs⟩⟩
  rw [this]

theorem par_sing {α : Type} (d : DecidableEq α) (S T : Finset α) (c : α)
    (h : (c ∈ S ∧ c ∉ T) ∨ (c ∈ T ∧ c ∉ S)) :
    (S ∩ {c}).card % 2 ≠ (T ∩ {c}).card % 2 := by
  have e1 : ∀ X : Finset α, c ∈ X → (X ∩ {c}).card = 1 := by
    intro X hX
    have : X ∩ {c} = {c} := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_singleton]
      constructor
      · exact fun h => h.2
      · intro h
        exact ⟨h ▸ hX, h⟩
    rw [this, Finset.card_singleton]
  have e0 : ∀ X : Finset α, c ∉ X → (X ∩ {c}).card = 0 := by
    intro X hX
    rw [Finset.card_eq_zero]
    ext x
    simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
    rintro ⟨h1, h2⟩
    exact hX (h2 ▸ h1)
  rcases h with ⟨a, b⟩ | ⟨a, b⟩
  · rw [e1 S a, e0 T b]
    omega
  · rw [e0 S b, e1 T a]
    omega

theorem sup_spec {β : Type} (s : Finset β) (p : β → Prop) (d : DecidablePred p) (f : β → ℕ) (b0 : β)
    (h0 : b0 ∈ s) (hp0 : p b0) :
    (∀ I ∈ s, p I → f I ≤ (s.filter p).sup f) ∧ ∃ I ∈ s, p I ∧ f I = (s.filter p).sup f := by
  constructor
  · intro I hI hp
    exact Finset.le_sup (f := f) (Finset.mem_filter.2 ⟨hI, hp⟩)
  · obtain ⟨I, hI, hsup⟩ := Finset.exists_mem_eq_sup (s.filter p) ⟨b0, Finset.mem_filter.2 ⟨h0, hp0⟩⟩ f
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hI
    exact ⟨I, h1, h2, hsup.symm⟩

theorem mem_image' {α β : Type} (d : DecidableEq β) (f : α → β) (s : Finset α) (b : β) :
    b ∈ s.image f ↔ ∃ a ∈ s, f a = b := Finset.mem_image

theorem mem_filter' {α : Type} (p : α → Prop) (d : DecidablePred p) (s : Finset α) (a : α) :
    a ∈ s.filter p ↔ a ∈ s ∧ p a := Finset.mem_filter

end PEqualNP.Outside.L_lib_1742

theorem PEqualNP.Outside.L_lib_1742 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n k r : Nat) (σ : Equiv.Perm (Fin n)), 0 < k → k < n → 2 ≤ r →
  let good := fun π : Equiv.Perm (Fin n) => ∀ i, π i = i ∨ π i = σ i
  let ColSet := Finset (Fin n)
  let blocks := (Finset.univ : ColSet).image (fun x =>
    Finset.univ.filter (fun y => ∃ j : Nat, (σ^[j]) x = y))
  let allowed := fun (l j : Nat) => 0 < j ∧ j < l ∧ j ≤ k ∧ k ≤ j + (n-l)
  let alpha := fun (B : ColSet) => (B.powerset.filter (fun I =>
    ∀ x ∈ I, ∀ j ∈ Finset.range B.card, allowed B.card j → (σ^[j]) x ∉ I)).sup Finset.card
  let price := ((blocks.filter (fun B => 1 < B.card)).sum (fun B =>
    (r/2)*B.card + (r % 2)*(B.card-alpha B)))
  let works := fun {h : Nat} (P : Fin h → ColSet) =>
    ∀ (U : ColSet) (π ρ : Equiv.Perm (Fin n)), U.card = k → good π → good ρ →
      let S := U.image (fun i => π i)
      let T := U.image (fun i => ρ i)
      S ≠ T → r ≤ (Finset.univ.filter (fun j =>
        (S ∩ P j).card % 2 ≠ (T ∩ P j).card % 2)).card
  (∀ (h : Nat) (P : Fin h → ColSet), works P → price ≤ ∑ j, (P j).card) ∧
    ∃ P : Fin price → ColSet, works P ∧ ∀ j, (P j).card = 1) := by
  intro n k r σ hk hkn hr good ColSet blocks allowed alpha price works
  have hblk : ∀ B, B ∈ blocks → ∃ z, ∀ y, y ∈ B ↔ ∃ i, (⇑σ)^[i] z = y := by
    intro B hB
    obtain ⟨z, _, hz⟩ := (PEqualNP.Outside.L_lib_1742.mem_image' _ _ _ _).1 hB
    refine ⟨z, fun y => ?_⟩
    rw [← hz]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hblk2 : ∀ z, ∃ B, B ∈ blocks ∧ ∀ y, y ∈ B ↔ ∃ i, (⇑σ)^[i] z = y := by
    intro z
    refine ⟨_, (PEqualNP.Outside.L_lib_1742.mem_image' _ _ _ _).2 ⟨z, Finset.mem_univ _, rfl⟩, fun y => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hs : ∀ B : Finset (Fin n),
      (∀ I ∈ B.powerset, (∀ x ∈ I, ∀ j ∈ Finset.range B.card, allowed B.card j → (⇑σ)^[j] x ∉ I) →
        I.card ≤ alpha B) ∧
      ∃ I ∈ B.powerset, (∀ x ∈ I, ∀ j ∈ Finset.range B.card, allowed B.card j → (⇑σ)^[j] x ∉ I) ∧
        I.card = alpha B :=
    fun B => PEqualNP.Outside.L_lib_1742.sup_spec B.powerset _ _ Finset.card ∅
      (Finset.empty_mem_powerset _) (fun x hx => absurd hx (Finset.notMem_empty x))
  constructor
  · intro h P hw
    let m : Fin n → ℕ := fun x => (Finset.univ.filter (fun j : Fin h => x ∈ P j)).card
    have hsum : ∑ j, (P j).card = ∑ x, m x := by
      have e1 : ∀ j, (P j).card = ∑ x, if x ∈ P j then 1 else 0 := by
        intro j
        rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
        congr 1
        ext x
        simp
      have e2 : ∀ x, m x = ∑ j, if x ∈ P j then 1 else 0 := fun x => Finset.card_filter _ _
      rw [Finset.sum_congr rfl (fun j _ => e1 j), Finset.sum_comm]
      exact Finset.sum_congr rfl (fun x _ => (e2 x).symm)
    have hedge : ∀ z i j, 0 < j → j < Function.minimalPeriod (⇑σ) z → j ≤ k →
        k ≤ j + (n - Function.minimalPeriod (⇑σ) z) →
        r ≤ m ((⇑σ)^[i] z) + m ((⇑σ)^[j] ((⇑σ)^[i] z)) := by
      intro z i j h0 h1 h2 h3
      obtain ⟨U, ρ, hUc, hρ, ⟨hxU, hxn⟩, hD⟩ :=
        PEqualNP.Outside.L_lib_1742.edge_real σ z k i j h0 h1 h2 h3
      have hw' := hw U 1 ρ hUc (fun y => Or.inl rfl) hρ (by
        intro e
        have h1 := (Finset.ext_iff.1 e ((⇑σ)^[i] z)).1 ((PEqualNP.Outside.L_lib_1742.mem_image' _ _ _ _).2 ⟨_, hxU, rfl⟩)
        obtain ⟨u, hu, eu⟩ := (PEqualNP.Outside.L_lib_1742.mem_image' _ _ _ _).1 h1
        exact hxn u hu eu)
      calc r ≤ _ := hw'
        _ ≤ (Finset.univ.filter (fun jj => (⇑σ)^[i] z ∈ P jj) ∪
            Finset.univ.filter (fun jj => (⇑σ)^[j] ((⇑σ)^[i] z) ∈ P jj)).card := by
          apply Finset.card_le_card
          intro jj hjj
          have hp := ((PEqualNP.Outside.L_lib_1742.mem_filter' _ _ _ _).1 hjj).2
          obtain ⟨y, hyP, hy⟩ := PEqualNP.Outside.L_lib_1742.par_diff _ _ _ _ hp
          have hy' : y = (⇑σ)^[i] z ∨ y = (⇑σ)^[j] ((⇑σ)^[i] z) := by
            apply hD
            rcases hy with ⟨hyS, hyT⟩ | ⟨hyT, hyS⟩
            · obtain ⟨u, hu, e⟩ := (PEqualNP.Outside.L_lib_1742.mem_image' _ _ _ _).1 hyS
              have e' : u = y := e
              exact Or.inl ⟨e' ▸ hu, fun ⟨v, hv, ev⟩ => hyT ((PEqualNP.Outside.L_lib_1742.mem_image' _ _ _ _).2 ⟨v, hv, ev⟩)⟩
            · obtain ⟨u, hu, e⟩ := (PEqualNP.Outside.L_lib_1742.mem_image' _ _ _ _).1 hyT
              refine Or.inr ⟨⟨u, hu, e⟩, fun hyU => hyS ((PEqualNP.Outside.L_lib_1742.mem_image' _ _ _ _).2 ⟨y, hyU, rfl⟩)⟩
          rcases hy' with e | e
          · rw [e] at hyP
            exact Finset.mem_union_left _ ((PEqualNP.Outside.L_lib_1742.mem_filter' _ _ _ _).2 ⟨Finset.mem_univ _, hyP⟩)
          · rw [e] at hyP
            exact Finset.mem_union_right _ ((PEqualNP.Outside.L_lib_1742.mem_filter' _ _ _ _).2 ⟨Finset.mem_univ _, hyP⟩)
        _ ≤ _ := Finset.card_union_le _ _
    calc price ≤ ∑ B ∈ _, ∑ x ∈ B, m x := Finset.sum_le_sum (fun B hB => by
          obtain ⟨hB1, hB2⟩ := (PEqualNP.Outside.L_lib_1742.mem_filter' _ _ _ _).1 hB
          obtain ⟨z, hz⟩ := hblk B hB1
          have hc := PEqualNP.Outside.L_lib_1742.orb_card σ z B hz
          have hedgeB : ∀ i j, 0 < j → j < B.card → j ≤ k → k ≤ j + (n - B.card) →
              r ≤ m ((⇑σ)^[i] z) + m ((⇑σ)^[j] ((⇑σ)^[i] z)) := by
            rw [hc]
            exact hedge z
          exact PEqualNP.Outside.L_lib_1742.block_lb σ z k r (alpha B) m hk hkn B hz hB2 hedgeB
            (fun I hI hind => (hs B).1 I (Finset.mem_powerset.2 hI) hind))
      _ ≤ ∑ x, m x := (PEqualNP.Outside.L_lib_1742.blocks_sum σ _
          (fun B hB => hblk B ((PEqualNP.Outside.L_lib_1742.mem_filter' _ _ _ _).1 hB).1) m).1
      _ = ∑ j, (P j).card := hsum.symm
  · have hsI := fun B => (hs B).2
    choose Ist hIst1 hIst2 hIst3 using hsI
    choose orbF horbF1 horbF2 using hblk2
    let m : Fin n → ℕ := fun x =>
      if σ x = x then 0 else r / 2 + (r % 2) * (if x ∈ Ist (orbF x) then 0 else 1)
    have hself : ∀ x, x ∈ orbF x := fun x => (horbF2 x x).2 ⟨0, rfl⟩
    have hB_of : ∀ B, B ∈ blocks → ∀ x ∈ B, orbF x = B := fun B hB x hx =>
      PEqualNP.Outside.L_lib_1742.orb_eq σ _ _ ⟨x, horbF2 x⟩ (hblk B hB) x (hself x) hx
    have hm0 : ∀ x, σ x = x → m x = 0 := fun x hx => by simp [m, hx]
    have hm1 : ∀ x, σ x ≠ x →
        m x = r / 2 + (r % 2) * (if x ∈ Ist (orbF x) then 0 else 1) := fun x hx => by simp [m, hx]
    have hcardz : ∀ z, (orbF z).card = Function.minimalPeriod (⇑σ) z := fun z =>
      PEqualNP.Outside.L_lib_1742.orb_card σ z _ (horbF2 z)
    have hprice : price = ∑ x, m x := by
      refine ((Finset.sum_congr rfl (fun B hB => ?_)).trans
        ((PEqualNP.Outside.L_lib_1742.blocks_sum σ _
          (fun B hB => hblk B ((PEqualNP.Outside.L_lib_1742.mem_filter' _ _ _ _).1 hB).1) m).2 ?_))
      · obtain ⟨hB1, hB2⟩ := (PEqualNP.Outside.L_lib_1742.mem_filter' _ _ _ _).1 hB
        have hsub : Ist B ⊆ B := Finset.mem_powerset.1 (hIst1 B)
        have hmB : ∀ x ∈ B, m x = r / 2 + (r % 2) * (if x ∈ Ist B then 0 else 1) := by
          intro x hx
          have hBx := hB_of B hB1 x hx
          have hne : σ x ≠ x := by
            intro hfix
            have h1 := (PEqualNP.Outside.L_lib_1742.per_one σ x).2 hfix
            have h2 := hcardz x
            rw [hBx] at h2
            omega
          rw [hm1 x hne, hBx]
        rw [Finset.sum_congr rfl hmB, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
          ← Finset.mul_sum]
        have h3 : ∑ x ∈ B, (if x ∈ Ist B then 0 else 1) = (B \ Ist B).card := by
          rw [Finset.card_eq_sum_ones, Finset.sum_ite, Finset.sum_const_zero, zero_add]
          congr 1
          ext x
          simp [Finset.mem_sdiff, Finset.mem_filter]
        have h4 := Finset.card_sdiff_add_card_eq_card hsub
        have h5 := hIst3 B
        have h6 : (B \ Ist B).card = B.card - alpha B := by omega
        rw [h3, h6]
        ring
      · intro x hx
        have hne : σ x ≠ x := fun hfix => hx (hm0 x hfix)
        refine ⟨orbF x, (PEqualNP.Outside.L_lib_1742.mem_filter' _ _ _ _).2 ⟨horbF1 x, ?_⟩, hself x⟩
        have h1 := PEqualNP.Outside.L_lib_1742.per_one σ x
        have h2 := hcardz x
        have h3 := PEqualNP.Outside.L_lib_1742.per_pos σ x
        have h4 : Function.minimalPeriod (⇑σ) x ≠ 1 := fun h => hne (h1.1 h)
        omega
    obtain ⟨c, hc⟩ := PEqualNP.Outside.L_lib_1742.listing m price hprice
    have hrt : r ≤ 4 * (r / 2) := by omega
    have h1 : ∀ y, σ y ≠ y → r / 2 ≤ m y := by
      intro y hy
      rw [hm1 y hy]
      exact Nat.le_add_right _ _
    have h2 : ∀ z i j, 0 < j → j < Function.minimalPeriod (⇑σ) z → j ≤ k →
        k ≤ j + (n - Function.minimalPeriod (⇑σ) z) →
        r ≤ m ((⇑σ)^[i] z) + m ((⇑σ)^[j] ((⇑σ)^[i] z)) := by
      intro z i j a b c' d
      have hfz : σ z ≠ z := by
        intro hfix
        have := (PEqualNP.Outside.L_lib_1742.per_one σ z).2 hfix
        omega
      have hBm := horbF1 z
      have hxB : (⇑σ)^[i] z ∈ orbF z := (horbF2 z _).2 ⟨i, rfl⟩
      have hx'e : (⇑σ)^[j] ((⇑σ)^[i] z) = (⇑σ)^[j + i] z := (Function.iterate_add_apply _ _ _ _).symm
      have hx'B : (⇑σ)^[j] ((⇑σ)^[i] z) ∈ orbF z := (horbF2 z _).2 ⟨j + i, hx'e.symm⟩
      have hmv1 := PEqualNP.Outside.L_lib_1742.mov σ z hfz i
      have hmv2 : σ ((⇑σ)^[j] ((⇑σ)^[i] z)) ≠ (⇑σ)^[j] ((⇑σ)^[i] z) := by
        rw [hx'e]
        exact PEqualNP.Outside.L_lib_1742.mov σ z hfz (j + i)
      rw [hm1 _ hmv1, hm1 _ hmv2, hB_of _ hBm _ hxB, hB_of _ hBm _ hx'B]
      rcases Nat.mod_two_eq_zero_or_one r with he | he
      · rw [he]
        omega
      · rw [he]
        have hcB := hcardz z
        by_cases hxI : (⇑σ)^[i] z ∈ Ist (orbF z)
        · have hnot := hIst2 (orbF z) _ hxI j (Finset.mem_range.2 (by omega))
            (show 0 < j ∧ j < (orbF z).card ∧ j ≤ k ∧ k ≤ j + (n - (orbF z).card) from
              ⟨a, by omega, c', by omega⟩)
          rw [if_pos hxI, if_neg hnot]
          omega
        · rw [if_neg hxI]
          split_ifs <;> omega
    refine ⟨fun j => {c j}, ?_, fun j => Finset.card_singleton _⟩
    intro U π ρ hUc hπ hρ S T hne
    have hSm : ∀ y, y ∈ S ↔ ∃ u ∈ U, π u = y := fun y => (PEqualNP.Outside.L_lib_1742.mem_image' _ _ _ _)
    have hTm : ∀ y, y ∈ T ↔ ∃ u ∈ U, ρ u = y := fun y => (PEqualNP.Outside.L_lib_1742.mem_image' _ _ _ _)
    have hex : ∃ w, (w ∈ S ∧ w ∉ T) ∨ (w ∈ T ∧ w ∉ S) := by
      by_contra hcon
      apply hne
      ext w
      constructor
      · intro hw
        by_contra hw'
        exact hcon ⟨w, Or.inl ⟨hw, hw'⟩⟩
      · intro hw
        by_contra hw'
        exact hcon ⟨w, Or.inr ⟨hw, hw'⟩⟩
    have hW : ∃ W : Finset (Fin n), (∀ x ∈ W, (x ∈ S ∧ x ∉ T) ∨ (x ∈ T ∧ x ∉ S)) ∧
        r ≤ ∑ x ∈ W, m x := by
      obtain ⟨w, hw | hw⟩ := hex
      · obtain ⟨W, hW1, hW2⟩ := PEqualNP.Outside.L_lib_1742.core σ k r (r / 2) m hrt h1 h2 U hUc π ρ
          hπ hρ w ((hSm w).1 hw.1) (fun h => hw.2 ((hTm w).2 h))
        refine ⟨W, fun x hx => ?_, hW2⟩
        rcases hW1 x hx with ⟨a, b⟩ | ⟨a, b⟩
        · exact Or.inl ⟨(hSm x).2 a, fun h => b ((hTm x).1 h)⟩
        · exact Or.inr ⟨(hTm x).2 a, fun h => b ((hSm x).1 h)⟩
      · obtain ⟨W, hW1, hW2⟩ := PEqualNP.Outside.L_lib_1742.core σ k r (r / 2) m hrt h1 h2 U hUc ρ π
          hρ hπ w ((hTm w).1 hw.1) (fun h => hw.2 ((hSm w).2 h))
        refine ⟨W, fun x hx => ?_, hW2⟩
        rcases hW1 x hx with ⟨a, b⟩ | ⟨a, b⟩
        · exact Or.inr ⟨(hTm x).2 a, fun h => b ((hSm x).1 h)⟩
        · exact Or.inl ⟨(hSm x).2 a, fun h => b ((hTm x).1 h)⟩
    obtain ⟨W, hW1, hW2⟩ := hW
    have hfib : (Finset.univ.filter (fun j => c j ∈ W)).card =
        ∑ x ∈ W, (Finset.univ.filter (fun j => c j = x)).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := c) (s := Finset.univ.filter (fun j => c j ∈ W))
        (t := W) (fun j hj => Finset.mem_coe.2 ((Finset.mem_filter.1 (Finset.mem_coe.1 hj)).2))]
      apply Finset.sum_congr rfl
      intro x hx
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨h ▸ hx, h⟩
    calc r ≤ ∑ x ∈ W, m x := hW2
      _ ≤ ∑ x ∈ W, (Finset.univ.filter (fun j => c j = x)).card :=
        Finset.sum_le_sum (fun x _ => hc x)
      _ = (Finset.univ.filter (fun j => c j ∈ W)).card := hfib.symm
      _ ≤ _ := Finset.card_le_card (fun j hj => (PEqualNP.Outside.L_lib_1742.mem_filter' _ _ _ _).2 ⟨Finset.mem_univ _,
        PEqualNP.Outside.L_lib_1742.par_sing _ S T (c j) (hW1 _ ((PEqualNP.Outside.L_lib_1742.mem_filter' _ _ _ _).1 hj).2)⟩)

import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2018

open Classical

private abbrev Msk (k : Nat) := Finset (Fin k × Bool)

private noncomputable def Uof {k : Nat} (τ : Msk k) : Finset (Fin k) :=
  Finset.univ.filter (fun j => ¬ ((j, false) ∈ τ ∧ (j, true) ∈ τ))

private def live {k : Nat} (τ : Msk k) : Prop := ∀ j, (j, false) ∈ τ ∨ (j, true) ∈ τ

private def insd {k : Nat} (w : Fin k → Bool) (τ : Msk k) : Prop := ∀ j, (j, w j) ∈ τ

private def cov {k : Nat} (τ : Msk k) (w : Fin k → Bool) (i : Fin k) : Prop :=
  insd w τ ∧ (i, !w i) ∉ τ

private noncomputable def cset {k : Nat} (P : Finset (Msk k)) (w : Fin k → Bool) (i : Fin k) :
    Finset (Msk k) :=
  P.filter (fun τ => cov τ w i)

private def Crit {k : Nat} (P : Finset (Msk k)) (t : Nat) : Prop := ∀ w i, t ≤ (cset P w i).card

private lemma mem_Uof {k : Nat} (τ : Msk k) (j : Fin k) :
    j ∈ Uof τ ↔ ¬ ((j, false) ∈ τ ∧ (j, true) ∈ τ) := by
  unfold Uof
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma insd_mem {k : Nat} {w : Fin k → Bool} {τ : Msk k} (h : insd w τ) (j : Fin k) (b : Bool) :
    (j, b) ∈ τ ↔ (b = w j ∨ j ∉ Uof τ) := by
  rw [mem_Uof, not_not]
  have h1 := h j
  constructor
  · intro hb
    by_cases hbw : b = w j
    · exact Or.inl hbw
    · right
      cases b <;> cases hw : w j <;> simp_all
  · rintro (rfl | ⟨h2, h3⟩)
    · exact h1
    · cases b
      · exact h2
      · exact h3

private lemma eq_of_insd {k : Nat} {w : Fin k → Bool} {τ τ' : Msk k} (h : insd w τ) (h' : insd w τ')
    (hU : Uof τ = Uof τ') : τ = τ' := by
  ext ⟨j, b⟩
  rw [insd_mem h, insd_mem h', hU]

private lemma cov_mem_U {k : Nat} {w : Fin k → Bool} {τ : Msk k} {i : Fin k} (h : cov τ w i) :
    i ∈ Uof τ := by
  rw [mem_Uof]
  rintro ⟨h1, h2⟩
  apply h.2
  cases hw : w i
  · simpa using h2
  · simpa using h1

private lemma live_of_insd {k : Nat} {w : Fin k → Bool} {τ : Msk k} (h : insd w τ) : live τ := by
  intro j
  have h1 := h j
  cases hw : w j
  · left; rwa [hw] at h1
  · right; rwa [hw] at h1

private noncomputable def tauOf {k : Nat} (U : Finset (Fin k)) (w : Fin k → Bool) : Msk k :=
  Finset.univ.filter (fun x : Fin k × Bool => x.2 = w x.1 ∨ x.1 ∉ U)

private lemma mem_tauOf {k : Nat} (U : Finset (Fin k)) (w : Fin k → Bool) (j : Fin k) (b : Bool) :
    (j, b) ∈ tauOf U w ↔ (b = w j ∨ j ∉ U) := by
  unfold tauOf
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma insd_tauOf {k : Nat} (U : Finset (Fin k)) (w : Fin k → Bool) : insd w (tauOf U w) :=
  fun j => (mem_tauOf U w j (w j)).2 (Or.inl rfl)

private lemma Uof_tauOf {k : Nat} (U : Finset (Fin k)) (w : Fin k → Bool) : Uof (tauOf U w) = U := by
  ext j
  rw [mem_Uof, mem_tauOf, mem_tauOf]
  constructor
  · intro h
    by_contra hj
    exact h ⟨Or.inr hj, Or.inr hj⟩
  · rintro hj ⟨h1, h2⟩
    rcases h1 with h1 | h1
    · rcases h2 with h2 | h2
      · exact absurd (h1.trans h2.symm) (by decide)
      · exact h2 hj
    · exact h1 hj

private lemma cov_tauOf {k : Nat} {U : Finset (Fin k)} (w : Fin k → Bool) {i : Fin k} (hi : i ∈ U) :
    cov (tauOf U w) w i := by
  refine ⟨insd_tauOf U w, fun h => ?_⟩
  rw [mem_tauOf] at h
  rcases h with h | h
  · cases hw : w i <;> simp [hw] at h
  · exact h hi

private lemma insd_tauOf_univ {k : Nat} (w v : Fin k → Bool) : insd v (tauOf Finset.univ w) ↔ v = w := by
  constructor
  · intro h
    funext j
    have := (mem_tauOf Finset.univ w j (v j)).1 (h j)
    rcases this with h1 | h1
    · exact h1
    · exact absurd (Finset.mem_univ j) h1
  · rintro rfl
    exact insd_tauOf _ _

private lemma card_insd_le {k : Nat} (τ : Msk k) :
    (Finset.univ.filter (fun w : Fin k → Bool => insd w τ)).card ≤ 2 ^ (k - (Uof τ).card) := by
  have hc : ((Uof τ)ᶜ.powerset).card = 2 ^ (k - (Uof τ).card) := by
    rw [Finset.card_powerset, Finset.card_compl, Fintype.card_fin]
  rw [← hc]
  apply Finset.card_le_card_of_injOn (fun w => (Uof τ)ᶜ.filter (fun j => w j = true))
  · intro w _
    exact Finset.mem_powerset.2 (Finset.filter_subset _ _)
  · intro w hw w' hw' heq
    have hw := (Finset.mem_filter.1 hw).2
    have hw' := (Finset.mem_filter.1 hw').2
    funext j
    by_cases hj : j ∈ Uof τ
    · have h2 := (insd_mem hw' j (w j)).1 (hw j)
      rcases h2 with h2 | h2
      · exact h2
      · exact absurd hj h2
    · have h3 : j ∈ (Uof τ)ᶜ.filter (fun j => w j = true) ↔
          j ∈ (Uof τ)ᶜ.filter (fun j => w' j = true) := by
        have h4 : (Uof τ)ᶜ.filter (fun j => w j = true) = (Uof τ)ᶜ.filter (fun j => w' j = true) :=
          heq
        rw [h4]
      simp only [Finset.mem_filter, Finset.mem_compl, hj, not_false_eq_true, true_and] at h3
      exact Bool.eq_iff_iff.2 h3

private lemma card_U_le {k : Nat} (U : Finset (Fin k)) :
    (Finset.univ.filter (fun τ : Msk k => live τ ∧ Uof τ = U)).card ≤ 2 ^ U.card := by
  rw [← Finset.card_powerset]
  apply Finset.card_le_card_of_injOn (fun τ => U.filter (fun j => (j, true) ∈ τ))
  · intro τ _
    exact Finset.mem_powerset.2 (Finset.filter_subset _ _)
  · intro τ hτ τ' hτ' heq
    obtain ⟨hl, hU⟩ := (Finset.mem_filter.1 hτ).2
    obtain ⟨hl', hU'⟩ := (Finset.mem_filter.1 hτ').2
    have heq' : U.filter (fun j => (j, true) ∈ τ) = U.filter (fun j => (j, true) ∈ τ') := heq
    have key : ∀ j, ((j, true) ∈ τ ↔ (j, true) ∈ τ') ∧ ((j, false) ∈ τ ↔ (j, false) ∈ τ') := by
      intro j
      by_cases hj : j ∈ U
      · have h1 : (j, true) ∈ τ ↔ (j, true) ∈ τ' := by
          have h0 : j ∈ U.filter (fun j => (j, true) ∈ τ) ↔
              j ∈ U.filter (fun j => (j, true) ∈ τ') := by rw [heq']
          simpa only [Finset.mem_filter, hj, true_and] using h0
        have h2 : ¬ ((j, false) ∈ τ ∧ (j, true) ∈ τ) := (mem_Uof τ j).1 (by rw [hU]; exact hj)
        have h2' : ¬ ((j, false) ∈ τ' ∧ (j, true) ∈ τ') :=
          (mem_Uof τ' j).1 (by rw [hU']; exact hj)
        have h3 := hl j
        have h3' := hl' j
        refine ⟨h1, ?_⟩
        tauto
      · have h2 : (j, false) ∈ τ ∧ (j, true) ∈ τ :=
          not_not.1 (fun h => hj (by rw [← hU]; exact (mem_Uof τ j).2 h))
        have h2' : (j, false) ∈ τ' ∧ (j, true) ∈ τ' :=
          not_not.1 (fun h => hj (by rw [← hU']; exact (mem_Uof τ' j).2 h))
        exact ⟨⟨fun _ => h2'.2, fun _ => h2.2⟩, ⟨fun _ => h2'.1, fun _ => h2.1⟩⟩
    ext ⟨j, b⟩
    cases b
    · exact (key j).2
    · exact (key j).1

private lemma cov_count {k : Nat} (τ : Msk k) :
    (Finset.univ.filter (fun π : (Fin k → Bool) × Fin k => cov τ π.1 π.2)).card
      ≤ 2 ^ (k - (Uof τ).card) * (Uof τ).card := by
  calc (Finset.univ.filter (fun π : (Fin k → Bool) × Fin k => cov τ π.1 π.2)).card
      ≤ ((Finset.univ.filter (fun w : Fin k → Bool => insd w τ)) ×ˢ (Uof τ)).card := by
        apply Finset.card_le_card
        intro π hπ
        have hc := (Finset.mem_filter.1 hπ).2
        exact Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hc.1⟩, cov_mem_U hc⟩
    _ = (Finset.univ.filter (fun w : Fin k → Bool => insd w τ)).card * (Uof τ).card :=
        Finset.card_product _ _
    _ ≤ _ := Nat.mul_le_mul_right _ (card_insd_le τ)

private lemma cov_count_dead {k : Nat} (τ : Msk k) (h : ¬ live τ) :
    (Finset.univ.filter (fun π : (Fin k → Bool) × Fin k => cov τ π.1 π.2)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro π _ hc
  exact h (live_of_insd hc.1)

private lemma dbl {k : Nat} (P : Finset (Msk k)) (t : Nat) (h : Crit P t) :
    (2 ^ k * k) * t ≤
      ∑ τ ∈ P, (Finset.univ.filter (fun π : (Fin k → Bool) × Fin k => cov τ π.1 π.2)).card := by
  have h1 : (2 ^ k * k) * t = ∑ _π : (Fin k → Bool) × Fin k, t := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, smul_eq_mul]
  rw [h1]
  calc ∑ _π : (Fin k → Bool) × Fin k, t
      ≤ ∑ π : (Fin k → Bool) × Fin k, (cset P π.1 π.2).card :=
        Finset.sum_le_sum (fun π _ => h π.1 π.2)
    _ = ∑ π : (Fin k → Bool) × Fin k, ∑ τ ∈ P, (if cov τ π.1 π.2 then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro π _
        unfold cset
        rw [Finset.card_filter]
    _ = ∑ τ ∈ P, ∑ π : (Fin k → Bool) × Fin k, (if cov τ π.1 π.2 then 1 else 0) :=
        Finset.sum_comm
    _ = _ := by
        apply Finset.sum_congr rfl
        intro τ _
        rw [Finset.card_filter]

private lemma sum_low (k h : Nat) (hh : h ≤ k + 1) (g : ℕ → ℕ) :
    ∑ U : Finset (Fin k), (if 1 ≤ U.card ∧ U.card < h then g U.card else 0)
      = ∑ a ∈ Finset.range h, if a = 0 then 0 else k.choose a * g a := by
  have h1 := Finset.sum_powerset_apply_card (α := ℕ)
    (fun a => if 1 ≤ a ∧ a < h then g a else 0) (x := (Finset.univ : Finset (Fin k)))
  rw [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin] at h1
  refine h1.trans ?_
  refine (Finset.sum_subset (Finset.range_mono hh) ?_).symm.trans ?_
  · intro a _ ha
    have : ¬ a < h := fun h' => ha (Finset.mem_range.2 h')
    rw [if_neg (fun h' => this h'.2), smul_zero]
  · apply Finset.sum_congr rfl
    intro a ha
    have := Finset.mem_range.1 ha
    by_cases h0 : a = 0
    · rw [if_pos h0, if_neg (by omega), smul_zero]
    · rw [if_neg h0, if_pos ⟨by omega, this⟩, smul_eq_mul]

private lemma cap_ge {k h a : Nat} (ha : 1 ≤ a) (hah : a ≤ h) (hhk : h ≤ k) :
    2 ^ (k - h) * h ≤ 2 ^ (k - a) * a := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hah
  have h1 : k - a = (k - (a + e)) + e := by omega
  rw [h1, pow_add]
  have h2 : e < 2 ^ e := Nat.lt_two_pow_self
  have h3 : a + e ≤ 2 ^ e * a := by nlinarith
  calc 2 ^ (k - (a + e)) * (a + e) ≤ 2 ^ (k - (a + e)) * (2 ^ e * a) := Nat.mul_le_mul_left _ h3
    _ = 2 ^ (k - (a + e)) * 2 ^ e * a := by ring

private lemma cap_le {k h a : Nat} (hh : 1 ≤ h) (hha : h ≤ a) (hak : a ≤ k) :
    2 ^ (k - a) * a ≤ 2 ^ (k - h) * h := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hha
  have h1 : k - h = (k - (h + e)) + e := by omega
  rw [h1, pow_add]
  have h2 : e < 2 ^ e := Nat.lt_two_pow_self
  have h3 : h + e ≤ 2 ^ e * h := by nlinarith
  calc 2 ^ (k - (h + e)) * (h + e) ≤ 2 ^ (k - (h + e)) * (2 ^ e * h) := Nat.mul_le_mul_left _ h3
    _ = 2 ^ (k - (h + e)) * 2 ^ e * h := by ring

private noncomputable def cnt {k : Nat} (τ : Msk k) : ℕ :=
  (Finset.univ.filter (fun π : (Fin k → Bool) × Fin k => cov τ π.1 π.2)).card

private noncomputable def LowM (k h : Nat) : Finset (Msk k) :=
  Finset.univ.filter (fun τ => live τ ∧ 1 ≤ (Uof τ).card ∧ (Uof τ).card < h)

private lemma lower {k h : Nat} (hh1 : 1 ≤ h) (hhk : h ≤ k) (P : Finset (Msk k)) (t : Nat)
    (hC : Crit P t) :
    2 ^ k * k * t ≤ 2 ^ (k - h) * h * P.card +
      ∑ a ∈ Finset.range h, (if a = 0 then 0 else
        k.choose a * (2 ^ a * (2 ^ (k - a) * a - 2 ^ (k - h) * h))) := by
  have hUk : ∀ τ : Msk k, (Uof τ).card ≤ k := fun τ => by
    have := Finset.card_le_univ (Uof τ)
    rwa [Fintype.card_fin] at this
  have h1 : ∀ τ ∈ P, cnt τ ≤ 2 ^ (k - h) * h +
      (if τ ∈ LowM k h then 2 ^ (k - (Uof τ).card) * (Uof τ).card - 2 ^ (k - h) * h else 0) := by
    intro τ _
    have hcc : cnt τ ≤ 2 ^ (k - (Uof τ).card) * (Uof τ).card := cov_count τ
    by_cases hτ : τ ∈ LowM k h
    · rw [if_pos hτ]
      omega
    · rw [if_neg hτ, add_zero]
      by_cases hl : live τ
      · by_cases h0 : (Uof τ).card = 0
        · rw [h0, mul_zero] at hcc
          omega
        · have hge : h ≤ (Uof τ).card := by
            by_contra hlt
            exact hτ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hl, by omega, by omega⟩)
          exact le_trans hcc (cap_le hh1 hge (hUk τ))
      · have h0 : cnt τ = 0 := cov_count_dead τ hl
        omega
  have h2 : ∑ τ ∈ P, (if τ ∈ LowM k h then
        2 ^ (k - (Uof τ).card) * (Uof τ).card - 2 ^ (k - h) * h else 0)
      ≤ ∑ τ ∈ LowM k h, (2 ^ (k - (Uof τ).card) * (Uof τ).card - 2 ^ (k - h) * h) := by
    rw [← Finset.sum_filter]
    apply Finset.sum_le_sum_of_subset
    intro τ hτ
    exact (Finset.mem_filter.1 hτ).2
  have h3 : ∑ τ ∈ LowM k h, (2 ^ (k - (Uof τ).card) * (Uof τ).card - 2 ^ (k - h) * h)
      ≤ ∑ U : Finset (Fin k), (if 1 ≤ U.card ∧ U.card < h then
          2 ^ U.card * (2 ^ (k - U.card) * U.card - 2 ^ (k - h) * h) else 0) := by
    rw [← Finset.sum_fiberwise (LowM k h) (fun τ => Uof τ)]
    apply Finset.sum_le_sum
    intro U _
    by_cases hU : 1 ≤ U.card ∧ U.card < h
    · rw [if_pos hU]
      have e : ∑ τ ∈ (LowM k h).filter (fun τ => Uof τ = U),
          (2 ^ (k - (Uof τ).card) * (Uof τ).card - 2 ^ (k - h) * h)
          = ∑ _τ ∈ (LowM k h).filter (fun τ => Uof τ = U),
            (2 ^ (k - U.card) * U.card - 2 ^ (k - h) * h) := by
        apply Finset.sum_congr rfl
        intro τ hτ
        rw [(Finset.mem_filter.1 hτ).2]
      rw [e, Finset.sum_const, smul_eq_mul]
      apply Nat.mul_le_mul_right
      refine le_trans (Finset.card_le_card ?_) (card_U_le U)
      intro τ hτ
      obtain ⟨hτ1, hτ2⟩ := Finset.mem_filter.1 hτ
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hτ1).2.1, hτ2⟩
    · rw [if_neg hU]
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro τ hτ
      obtain ⟨hτ1, hτ2⟩ := Finset.mem_filter.1 hτ
      exfalso
      apply hU
      rw [← hτ2]
      exact (Finset.mem_filter.1 hτ1).2.2
  have h4 := sum_low k h (by omega) (fun a => 2 ^ a * (2 ^ (k - a) * a - 2 ^ (k - h) * h))
  have h5 : ∑ τ ∈ P, cnt τ ≤ 2 ^ (k - h) * h * P.card + ∑ τ ∈ P, (if τ ∈ LowM k h then
        2 ^ (k - (Uof τ).card) * (Uof τ).card - 2 ^ (k - h) * h else 0) := by
    have := Finset.sum_le_sum h1
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm] at this
    exact this
  have h6 : 2 ^ k * k * t ≤ ∑ τ ∈ P, cnt τ := dbl P t hC
  rw [← h4]
  omega

private lemma lowerF {k h z t : Nat} (hk : 1 ≤ k) (hh2 : 2 ≤ h) (hhk : h ≤ k)
    (ht : t = (Finset.range (h-1)).sum (fun a => Nat.choose (k-1) a) + z)
    (P : Finset (Msk k)) (hC : Crit P t) :
    h * (∑ a ∈ Finset.range h, if a = 0 then 0 else 2 ^ a * Nat.choose k a) + 2 ^ h * k * z
      ≤ h * P.card := by
  have hL := lower (by omega) hhk P t hC
  have hid1 : (∑ a ∈ Finset.range h, (if a = 0 then 0 else
        k.choose a * (2 ^ a * (2 ^ (k - a) * a - 2 ^ (k - h) * h))))
      + (∑ a ∈ Finset.range h, (if a = 0 then 0 else 2 ^ a * Nat.choose k a)) * (2 ^ (k-h) * h)
      = ∑ a ∈ Finset.range h, (if a = 0 then 0 else k.choose a * a * 2 ^ k) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    have hah := Finset.mem_range.1 ha
    by_cases h0 : a = 0
    · rw [if_pos h0, if_pos h0, if_pos h0, zero_mul, add_zero]
    · rw [if_neg h0, if_neg h0, if_neg h0]
      have hge := cap_ge (k := k) (h := h) (a := a) (by omega) hah.le hhk
      have hpow : 2 ^ a * 2 ^ (k - a) = 2 ^ k := by
        rw [← pow_add]
        congr 1
        omega
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hge
      rw [hr, Nat.add_sub_cancel_left]
      calc k.choose a * (2 ^ a * r) + 2 ^ a * k.choose a * (2 ^ (k - h) * h)
          = k.choose a * (2 ^ a * (2 ^ (k - h) * h + r)) := by ring
        _ = k.choose a * (2 ^ a * (2 ^ (k - a) * a)) := by rw [hr]
        _ = k.choose a * a * (2 ^ a * 2 ^ (k - a)) := by ring
        _ = k.choose a * a * 2 ^ k := by rw [hpow]
  have hid2 : ∑ a ∈ Finset.range h, (if a = 0 then 0 else k.choose a * a * 2 ^ k)
      = 2 ^ k * k * ∑ a ∈ Finset.range (h - 1), (k - 1).choose a := by
    obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [Finset.sum_range_succ', if_pos rfl, add_zero, Nat.add_sub_cancel, Nat.add_sub_cancel,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [if_neg (Nat.succ_ne_zero a)]
    have := Nat.add_one_mul_choose_eq k' a
    calc (k' + 1).choose (a + 1) * (a + 1) * 2 ^ (k' + 1)
        = ((k' + 1) * k'.choose a) * 2 ^ (k' + 1) := by rw [this]
      _ = 2 ^ (k' + 1) * (k' + 1) * k'.choose a := by ring
  have hpow : 2 ^ k = 2 ^ (k - h) * 2 ^ h := by
    rw [← pow_add]
    congr 1
    omega
  generalize hn : (∑ a ∈ Finset.range h, if a = 0 then 0 else 2 ^ a * Nat.choose k a) = n at *
  generalize hSD : (∑ a ∈ Finset.range h, (if a = 0 then 0 else
        k.choose a * (2 ^ a * (2 ^ (k - a) * a - 2 ^ (k - h) * h)))) = SD at *
  generalize hS1 : (∑ a ∈ Finset.range (h - 1), (k - 1).choose a) = S1 at *
  rw [hid2] at hid1
  subst ht
  have hfin : 2 ^ (k - h) * (h * n + 2 ^ h * k * z) ≤ 2 ^ (k - h) * (h * P.card) := by
    have e1 : 2 ^ (k - h) * (h * n + 2 ^ h * k * z) = 2 ^ k * k * z + n * (2 ^ (k - h) * h) := by
      rw [hpow]; ring
    have e2 : 2 ^ k * k * (S1 + z) = 2 ^ k * k * S1 + 2 ^ k * k * z := by ring
    have e3 : 2 ^ (k - h) * (h * P.card) = 2 ^ (k - h) * h * P.card := by ring
    rw [e1, e3]
    rw [e2] at hL
    omega
  exact Nat.le_of_mul_le_mul_left hfin (by positivity)

private noncomputable def deg {k : Nat} (F : Finset (Finset (Fin k))) (i : Fin k) : ℕ :=
  (F.filter (fun U => i ∈ U)).card

private lemma deg_swap {k : Nat} (F : Finset (Finset (Fin k))) (S T : Finset (Fin k)) (hS : S ∈ F)
    (hT : T ∉ F) (j : Fin k) :
    deg (insert T (F.erase S)) j + (if j ∈ S then 1 else 0)
      = deg F j + (if j ∈ T then 1 else 0) := by
  unfold deg
  rw [Finset.filter_insert, Finset.filter_erase]
  have hT' : T ∉ (F.filter (fun U => j ∈ U)).erase S :=
    fun h => hT (Finset.mem_of_mem_filter _ (Finset.mem_of_mem_erase h))
  by_cases hjS : j ∈ S
  · have hSf : S ∈ F.filter (fun U => j ∈ U) := Finset.mem_filter.2 ⟨hS, hjS⟩
    have hpos : 0 < (F.filter (fun U => j ∈ U)).card := Finset.card_pos.2 ⟨S, hSf⟩
    by_cases hjT : j ∈ T
    · simp only [hjT, hjS, if_true]
      rw [Finset.card_insert_of_notMem hT', Finset.card_erase_of_mem hSf]
      omega
    · simp only [hjT, hjS, if_true, if_false]
      rw [Finset.card_erase_of_mem hSf]
      omega
  · have hSf : S ∉ F.filter (fun U => j ∈ U) := fun h => hjS (Finset.mem_filter.1 h).2
    rw [Finset.erase_eq_of_notMem hSf] at hT' ⊢
    by_cases hjT : j ∈ T
    · simp only [hjT, hjS, if_true, if_false]
      rw [Finset.card_insert_of_notMem hT']
    · simp only [hjT, hjS, if_false]

private lemma exists_regular (k h N : Nat) (hN : N ≤ k.choose h) :
    ∃ F : Finset (Finset (Fin k)), (∀ U ∈ F, U.card = h) ∧ F.card = N ∧
      ∀ u v, deg F u ≤ deg F v + 1 := by
  have hne : (((Finset.univ : Finset (Fin k)).powersetCard h).powersetCard N).Nonempty := by
    apply Finset.powersetCard_nonempty.2
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact hN
  obtain ⟨F, hF, hmin⟩ := Finset.exists_min_image _
    (fun F : Finset (Finset (Fin k)) => ∑ j, (deg F j) ^ 2) hne
  obtain ⟨hFsub, hFcard⟩ := Finset.mem_powersetCard.1 hF
  have hFh : ∀ U ∈ F, U.card = h := fun U hU => (Finset.mem_powersetCard.1 (hFsub hU)).2
  refine ⟨F, hFh, hFcard, ?_⟩
  intro u v
  by_contra hlt0
  have hlt : deg F v + 2 ≤ deg F u := by omega
  have huv : u ≠ v := by
    rintro rfl
    omega
  have hsplit : ∀ a b : Fin k, deg F a = (F.filter (fun S => a ∈ S ∧ b ∈ S)).card
      + (F.filter (fun S => a ∈ S ∧ ¬ b ∈ S)).card := by
    intro a b
    unfold deg
    rw [← Finset.card_filter_add_card_filter_not (s := F.filter (fun S => a ∈ S))
      (fun S => b ∈ S), Finset.filter_filter, Finset.filter_filter]
  have hA := hsplit u v
  have hB := hsplit v u
  have hsym : (F.filter (fun S => v ∈ S ∧ u ∈ S)) = (F.filter (fun S => u ∈ S ∧ v ∈ S)) := by
    apply Finset.filter_congr
    intro S _
    exact and_comm
  rw [hsym] at hB
  have hAB : (F.filter (fun S => v ∈ S ∧ ¬ u ∈ S)).card
      < (F.filter (fun S => u ∈ S ∧ ¬ v ∈ S)).card := by omega
  have hex : ∃ S ∈ F.filter (fun S => u ∈ S ∧ ¬ v ∈ S),
      insert v (S.erase u) ∉ F.filter (fun S => v ∈ S ∧ ¬ u ∈ S) := by
    by_contra hcon
    push Not at hcon
    have := Finset.card_le_card_of_injOn (fun S : Finset (Fin k) => insert v (S.erase u)) hcon (by
      intro S hS S' hS' heq
      have hS := (Finset.mem_filter.1 hS).2
      have hS' := (Finset.mem_filter.1 hS').2
      have e1 : insert u ((insert v (S.erase u)).erase v) = S := by
        rw [Finset.erase_insert (fun h => hS.2 (Finset.mem_of_mem_erase h)),
          Finset.insert_erase hS.1]
      have e2 : insert u ((insert v (S'.erase u)).erase v) = S' := by
        rw [Finset.erase_insert (fun h => hS'.2 (Finset.mem_of_mem_erase h)),
          Finset.insert_erase hS'.1]
      have heq' : insert v (S.erase u) = insert v (S'.erase u) := heq
      rw [← e1, ← e2, heq'])
    omega
  obtain ⟨S, hSA, hTB⟩ := hex
  obtain ⟨hSF, huS, hvS⟩ := Finset.mem_filter.1 hSA
  obtain ⟨T, hTdef⟩ : ∃ T, T = insert v (S.erase u) := ⟨_, rfl⟩
  rw [← hTdef] at hTB
  have hvT : v ∈ T := by
    rw [hTdef]
    exact Finset.mem_insert_self _ _
  have huT : u ∉ T := by
    rw [hTdef]
    intro h
    rcases Finset.mem_insert.1 h with h | h
    · exact huv h
    · exact (Finset.notMem_erase u S) h
  have hTF : T ∉ F := fun h => hTB (Finset.mem_filter.2 ⟨h, hvT, huT⟩)
  have hTcard : T.card = h := by
    rw [hTdef, Finset.card_insert_of_notMem (fun h => hvS (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem huS]
    have h1 : 0 < S.card := Finset.card_pos.2 ⟨u, huS⟩
    have h2 := hFh S hSF
    omega
  have hF'mem : insert T (F.erase S) ∈
      ((Finset.univ : Finset (Fin k)).powersetCard h).powersetCard N := by
    rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro X hX
      rcases Finset.mem_insert.1 hX with hXT | hX
      · rw [hXT]
        exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hTcard⟩
      · exact hFsub (Finset.mem_of_mem_erase hX)
    · rw [Finset.card_insert_of_notMem (fun h => hTF (Finset.mem_of_mem_erase h)),
        Finset.card_erase_of_mem hSF]
      have : 0 < F.card := Finset.card_pos.2 ⟨S, hSF⟩
      omega
  have hmin' : ∑ j, deg F j ^ 2 ≤ ∑ j, deg (insert T (F.erase S)) j ^ 2 := hmin _ hF'mem
  have hd := deg_swap F S T hSF hTF
  have hdu : deg (insert T (F.erase S)) u + 1 = deg F u := by
    have := hd u
    rw [if_pos huS, if_neg huT] at this
    omega
  have hdv : deg (insert T (F.erase S)) v = deg F v + 1 := by
    have := hd v
    rw [if_neg hvS, if_pos hvT] at this
    omega
  have hdj : ∀ j, j ≠ u → j ≠ v → deg (insert T (F.erase S)) j = deg F j := by
    intro j hju hjv
    have := hd j
    have hiff : j ∈ S ↔ j ∈ T := by
      rw [hTdef, Finset.mem_insert, Finset.mem_erase]
      constructor
      · intro h
        exact Or.inr ⟨hju, h⟩
      · rintro (h | h)
        · exact absurd h hjv
        · exact h.2
    by_cases hjS : j ∈ S
    · rw [if_pos hjS, if_pos (hiff.1 hjS)] at this
      omega
    · rw [if_neg hjS, if_neg (fun h => hjS (hiff.2 h))] at this
      omega
  have hterm : ∀ j, (deg (insert T (F.erase S)) j) ^ 2 + (if j = u then 2 * deg F u - 1 else 0)
      = (deg F j) ^ 2 + (if j = v then 2 * deg F v + 1 else 0) := by
    intro j
    by_cases hju : j = u
    · rw [hju, if_pos rfl, if_neg huv, ← hdu]
      have : 2 * (deg (insert T (F.erase S)) u + 1) - 1
          = 2 * deg (insert T (F.erase S)) u + 1 := by omega
      rw [this]
      ring
    · by_cases hjv : j = v
      · rw [hjv, if_neg (Ne.symm huv), if_pos rfl, hdv]
        ring
      · rw [if_neg hju, if_neg hjv, hdj j hju hjv]
  have hsum := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin k)) = Finset.univ)
    (fun j _ => hterm j)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    at hsum
  simp only [Finset.mem_univ, if_true] at hsum
  omega

private lemma sum_deg {k : Nat} (F : Finset (Finset (Fin k))) : ∑ i, deg F i = ∑ U ∈ F, U.card := by
  have h1 : ∀ i : Fin k, deg F i = ∑ U ∈ F, (if i ∈ U then 1 else 0) := by
    intro i
    unfold deg
    rw [Finset.card_filter]
  rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro U _
  have h2 : (Finset.univ.filter (fun i => i ∈ U)) = U := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  calc ∑ i : Fin k, (if i ∈ U then 1 else 0)
      = (Finset.univ.filter (fun i => i ∈ U)).card := (Finset.card_filter _ _).symm
    _ = U.card := by rw [h2]

private lemma exists_family (k h N z : Nat) (hN : N ≤ k.choose h) (hz : k * z ≤ h * N) :
    ∃ F : Finset (Finset (Fin k)), (∀ U ∈ F, U.card = h) ∧ F.card = N ∧ ∀ i, z ≤ deg F i := by
  obtain ⟨F, hFh, hFc, hreg⟩ := exists_regular k h N hN
  refine ⟨F, hFh, hFc, ?_⟩
  intro i
  by_contra hi0
  have hi : deg F i < z := by omega
  have hsum : ∑ j, deg F j = h * N := by
    rw [sum_deg, Finset.sum_congr rfl hFh, Finset.sum_const, hFc, smul_eq_mul, mul_comm]
  have hlt : ∑ j, deg F j < ∑ _j : Fin k, z := by
    apply Finset.sum_lt_sum
    · intro j _
      have := hreg j i
      omega
    · exact ⟨i, Finset.mem_univ _, hi⟩
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt
  omega

private lemma upper {k : Nat} (𝒰 : Finset (Finset (Fin k))) (t : Nat) (hdeg : ∀ i, t ≤ deg 𝒰 i) :
    ∃ P : Finset (Msk k), P.card ≤ ∑ U ∈ 𝒰, 2 ^ U.card ∧ Crit P t := by
  refine ⟨Finset.univ.filter (fun τ => live τ ∧ Uof τ ∈ 𝒰), ?_, ?_⟩
  · calc (Finset.univ.filter (fun τ : Msk k => live τ ∧ Uof τ ∈ 𝒰)).card
        ≤ (𝒰.biUnion (fun U => Finset.univ.filter (fun τ : Msk k => live τ ∧ Uof τ = U))).card := by
          apply Finset.card_le_card
          intro τ hτ
          obtain ⟨hl, hU⟩ := (Finset.mem_filter.1 hτ).2
          exact Finset.mem_biUnion.2 ⟨Uof τ, hU, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl, rfl⟩⟩
      _ ≤ ∑ U ∈ 𝒰, (Finset.univ.filter (fun τ : Msk k => live τ ∧ Uof τ = U)).card :=
          Finset.card_biUnion_le
      _ ≤ _ := Finset.sum_le_sum (fun U _ => card_U_le U)
  · intro w i
    refine le_trans (hdeg i) ?_
    unfold deg cset
    apply Finset.card_le_card_of_injOn (fun U => tauOf U w)
    · intro U hU
      obtain ⟨hU1, hU2⟩ := Finset.mem_filter.1 hU
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,
        live_of_insd (insd_tauOf U w), ?_⟩, cov_tauOf w hU2⟩
      rw [Uof_tauOf]
      exact hU1
    · intro U _ U' _ heq
      have h2 : tauOf U w = tauOf U' w := heq
      rw [← Uof_tauOf U w, h2, Uof_tauOf]

private noncomputable def Low (k h : Nat) : Finset (Finset (Fin k)) :=
  Finset.univ.filter (fun U => 1 ≤ U.card ∧ U.card < h)

private lemma deg_Low (k h : Nat) (hh : h ≤ k + 1) (i : Fin k) :
    ∑ a ∈ Finset.range (h - 1), (k - 1).choose a ≤ deg (Low k h) i := by
  have hk : k - 1 + 1 = k := by
    have := i.isLt
    omega
  have hcard : ((Finset.univ.erase i).powerset.filter
      (fun V : Finset (Fin k) => V.card < h - 1)).card
      = ∑ a ∈ Finset.range (h-1), (k-1).choose a := by
    have h1 := Finset.sum_powerset_apply_card (α := ℕ)
      (fun a => if a < h - 1 then 1 else 0) (x := (Finset.univ.erase i : Finset (Fin k)))
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin, hk]
      at h1
    rw [Finset.card_filter]
    refine h1.trans ?_
    refine (Finset.sum_subset (Finset.range_mono (show h - 1 ≤ k by omega)) ?_).symm.trans ?_
    · intro a _ ha
      have : ¬ a < h - 1 := fun h' => ha (Finset.mem_range.2 h')
      rw [if_neg this, smul_zero]
    · apply Finset.sum_congr rfl
      intro a ha
      rw [if_pos (Finset.mem_range.1 ha), smul_eq_mul, mul_one]
  rw [← hcard]
  unfold deg
  apply Finset.card_le_card_of_injOn (fun V => insert i V)
  · intro V hV
    obtain ⟨hV1, hV2⟩ := Finset.mem_filter.1 hV
    have hiV : i ∉ V := fun h => Finset.notMem_erase i _ (Finset.mem_powerset.1 hV1 h)
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
      Finset.mem_insert_self _ _⟩
    rw [Finset.card_insert_of_notMem hiV]
    omega
  · intro V hV V' hV' heq
    have hiV : i ∉ V := fun h =>
      Finset.notMem_erase i _ (Finset.mem_powerset.1 (Finset.mem_filter.1 hV).1 h)
    have hiV' : i ∉ V' := fun h =>
      Finset.notMem_erase i _ (Finset.mem_powerset.1 (Finset.mem_filter.1 hV').1 h)
    have heq' : insert i V = insert i V' := heq
    rw [← Finset.erase_insert hiV, ← Finset.erase_insert hiV', heq']

private lemma cset_le {k : Nat} (P : Finset (Msk k)) (w : Fin k → Bool) (i : Fin k) :
    (cset P w i).card ≤ 2 ^ (k - 1) := by
  have hc : ((Finset.univ.erase i : Finset (Fin k)).powerset).card = 2 ^ (k - 1) := by
    rw [Finset.card_powerset, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin]
  rw [← hc]
  apply Finset.card_le_card_of_injOn (fun τ => (Uof τ).erase i)
  · intro τ _
    exact Finset.mem_powerset.2 (Finset.erase_subset_erase _ (Finset.subset_univ _))
  · intro τ hτ τ' hτ' heq
    have h1 := (Finset.mem_filter.1 hτ).2
    have h2 := (Finset.mem_filter.1 hτ').2
    apply eq_of_insd h1.1 h2.1
    have heq' : (Uof τ).erase i = (Uof τ').erase i := heq
    rw [← Finset.insert_erase (cov_mem_U h1), ← Finset.insert_erase (cov_mem_U h2), heq']

private theorem mem_sdiff_g {α : Type*} {d : DecidableEq α} {s t : Finset α} {a : α} :
    a ∈ s \ t ↔ a ∈ s ∧ a ∉ t := Finset.mem_sdiff

private theorem mem_union_g {α : Type*} {d : DecidableEq α} {s t : Finset α} {a : α} :
    a ∈ s ∪ t ↔ a ∈ s ∨ a ∈ t := Finset.mem_union

private theorem mem_image_g {α β : Type*} {d : DecidableEq β} {f : α → β} {s : Finset α} {b : β} :
    b ∈ s.image f ↔ ∃ a ∈ s, f a = b := Finset.mem_image

private theorem mem_pair_g {α : Type*} {d : DecidableEq α} {a b c : α} :
    c ∈ ({a, b} : Finset α) ↔ c = a ∨ c = b := by
  rw [Finset.mem_insert, Finset.mem_singleton]

private lemma fits_iff : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∀ (k : Nat) (accept : Msk k → Msk k → Prop),
    (∀ S T, accept S T ↔ ∃ word : Fin k → Bool, (∀ i, (i,word i) ∈ S) ∧ (∀ i, (i,word i) ∈ T)) →
    ∀ s loss gain : Nat,
    (∃ P : Finset (Msk k), P.card ≤ s ∧
          ∃ read : Finset (Msk k) → Msk k → Prop, ∀ S : Msk k,
            let truth := P.filter (fun test => accept S test)
            ∀ Y : Finset (Msk k), Y ⊆ P → (truth \ Y).card ≤ loss → (Y \ truth).card ≤ gain →
              ∀ T : Msk k, read Y T ↔ accept S T) ↔
      ∃ P : Finset (Msk k), P.card ≤ s ∧ Crit P (loss + gain + 1)) := by
  intro k accept hacc s loss gain
  constructor
  · rintro ⟨P, hP, read, hread⟩
    refine ⟨P, hP, ?_⟩
    intro w i
    by_contra hlt0
    have hlt : (cset P w i).card ≤ loss + gain := by omega
    obtain ⟨wf, hwfdef⟩ : ∃ wf : Fin k → Bool, wf = fun j => if j = i then !w i else w j :=
      ⟨_, rfl⟩
    have hwfi : wf i = !w i := by rw [hwfdef]; exact if_pos rfl
    have hwfj : ∀ j, j ≠ i → wf j = w j := fun j hj => by rw [hwfdef]; exact if_neg hj
    have hS1 : ∀ v : Fin k → Bool, insd v (tauOf (Finset.univ.erase i) w) ↔
        ∀ j, j ≠ i → v j = w j := by
      intro v
      constructor
      · intro h j hj
        rcases (mem_tauOf _ _ _ _).1 (h j) with h1 | h1
        · exact h1
        · exact absurd (Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩) h1
      · intro h j
        apply (mem_tauOf _ _ _ _).2
        by_cases hj : j = i
        · right
          rw [hj]
          exact Finset.notMem_erase _ _
        · left
          exact h j hj
    have hacc1 : ∀ τ, accept (tauOf (Finset.univ.erase i) w) τ ↔
        ∃ v : Fin k → Bool, (∀ j, j ≠ i → v j = w j) ∧ insd v τ := by
      intro τ
      rw [hacc]
      constructor
      · rintro ⟨v, h1, h2⟩
        exact ⟨v, (hS1 v).1 h1, h2⟩
      · rintro ⟨v, h1, h2⟩
        exact ⟨v, (hS1 v).2 h1, h2⟩
    have hacc2 : ∀ τ, accept (tauOf Finset.univ wf) τ ↔ insd wf τ := by
      intro τ
      rw [hacc]
      constructor
      · rintro ⟨v, h1, h2⟩
        have := (insd_tauOf_univ wf v).1 h1
        rw [this] at h2
        exact h2
      · intro h
        exact ⟨wf, insd_tauOf _ _, h⟩
    have hb : ∀ τ ∈ P, accept (tauOf (Finset.univ.erase i) w) τ →
        ¬ accept (tauOf Finset.univ wf) τ → τ ∈ cset P w i := by
      intro τ hτP h h2
      obtain ⟨v, hv1, hv2⟩ := (hacc1 τ).1 h
      have hvi : v i = w i := by
        by_contra hne
        have hvwf : v = wf := by
          funext j
          by_cases hj : j = i
          · rw [hj, hwfi]
            cases hv : v i <;> cases hw : w i <;> simp_all
          · rw [hwfj j hj]
            exact hv1 j hj
        apply h2
        rw [hacc2, ← hvwf]
        exact hv2
      have hvw : v = w := by
        funext j
        by_cases hj : j = i
        · rw [hj]
          exact hvi
        · exact hv1 j hj
      rw [hvw] at hv2
      refine Finset.mem_filter.2 ⟨hτP, hv2, fun hmem => h2 ((hacc2 τ).2 (fun j => ?_))⟩
      by_cases hj : j = i
      · rw [hj, hwfi]
        exact hmem
      · rw [hwfj j hj]
        exact hv2 j
    have ha : ∀ τ, accept (tauOf Finset.univ wf) τ → accept (tauOf (Finset.univ.erase i) w) τ :=
      fun τ h => (hacc1 τ).2 ⟨wf, hwfj, (hacc2 τ).1 h⟩
    have hc : ∀ τ ∈ cset P w i, τ ∈ P ∧ accept (tauOf (Finset.univ.erase i) w) τ := by
      intro τ hτ
      obtain ⟨hτP, hcov⟩ := Finset.mem_filter.1 hτ
      exact ⟨hτP, (hacc1 τ).2 ⟨w, fun _ _ => rfl, hcov.1⟩⟩
    obtain ⟨Y', hY'sub, hY'card⟩ := Finset.exists_subset_card_eq
      (show min gain (cset P w i).card ≤ (cset P w i).card from min_le_right _ _)
    have hcard2 := Finset.card_sdiff_add_card_eq_card hY'sub
    obtain ⟨Y, hYdef⟩ : ∃ Y : Finset (Msk k),
        Y = (P.filter (fun τ => accept (tauOf Finset.univ wf) τ)) ∪ Y' := ⟨_, rfl⟩
    have hYmem : ∀ τ, τ ∈ Y ↔ (τ ∈ P ∧ accept (tauOf Finset.univ wf) τ) ∨ τ ∈ Y' := by
      intro τ
      rw [hYdef, Finset.mem_union, Finset.mem_filter]
    have hYP : Y ⊆ P := by
      intro τ hτ
      rcases (hYmem τ).1 hτ with h | h
      · exact h.1
      · exact (hc τ (hY'sub h)).1
    have h1 := hread (tauOf (Finset.univ.erase i) w) Y hYP (by
      refine le_trans (Finset.card_le_card (t := cset P w i \ Y') ?_) (by omega)
      intro τ hτ
      obtain ⟨hτ1, hτ2⟩ := mem_sdiff_g.1 hτ
      obtain ⟨hτP, hτa⟩ := Finset.mem_filter.1 hτ1
      refine mem_sdiff_g.2 ⟨hb τ hτP hτa (fun h => hτ2 ((hYmem τ).2 (Or.inl ⟨hτP, h⟩))),
        fun h => hτ2 ((hYmem τ).2 (Or.inr h))⟩) (by
      refine le_trans (Finset.card_le_card (t := ∅) ?_) (by simp)
      intro τ hτ
      obtain ⟨hτ1, hτ2⟩ := mem_sdiff_g.1 hτ
      exfalso
      apply hτ2
      rcases (hYmem τ).1 hτ1 with h | h
      · exact Finset.mem_filter.2 ⟨h.1, ha τ h.2⟩
      · exact Finset.mem_filter.2 (hc τ (hY'sub h))) (tauOf Finset.univ w)
    have h2 := hread (tauOf Finset.univ wf) Y hYP (by
      refine le_trans (Finset.card_le_card (t := ∅) ?_) (by simp)
      intro τ hτ
      obtain ⟨hτ1, hτ2⟩ := mem_sdiff_g.1 hτ
      exact absurd ((hYmem τ).2 (Or.inl (Finset.mem_filter.1 hτ1))) hτ2) (by
      refine le_trans (Finset.card_le_card (t := Y') ?_) (by omega)
      intro τ hτ
      obtain ⟨hτ1, hτ2⟩ := mem_sdiff_g.1 hτ
      rcases (hYmem τ).1 hτ1 with h | h
      · exact absurd (Finset.mem_filter.2 h) hτ2
      · exact h) (tauOf Finset.univ w)
    have h3 : accept (tauOf (Finset.univ.erase i) w) (tauOf Finset.univ w) :=
      (hacc1 _).2 ⟨w, fun _ _ => rfl, insd_tauOf _ _⟩
    have h4 : insd wf (tauOf Finset.univ w) := (hacc2 _).1 (h2.1 (h1.2 h3))
    have h5 := (insd_tauOf_univ w wf).1 h4
    have h6 := hwfi
    rw [h5] at h6
    cases hw : w i <;> simp [hw] at h6
  · rintro ⟨P, hP, hC⟩
    refine ⟨P, hP, fun Y T => ∃ S : Msk k, (∃ A B : Finset (Msk k), A.card ≤ loss ∧
        B.card ≤ gain ∧ (∀ τ ∈ P, accept S τ → τ ∉ Y → τ ∈ A) ∧
        (∀ τ ∈ Y, ¬ accept S τ → τ ∈ B)) ∧ accept S T, ?_⟩
    intro S truth Y hY h1 h2 T
    have key : ∀ B0 : Finset (Msk k), (∀ τ, τ ∈ Y → ¬ accept S τ → τ ∈ B0) → B0.card ≤ gain →
        ∀ S' : Msk k, ∀ A B : Finset (Msk k), A.card ≤ loss → B.card ≤ gain →
        (∀ τ ∈ P, accept S' τ → τ ∉ Y → τ ∈ A) → accept S' T → accept S T := by
      intro B0 hB0 hB0c S' A B hA hB hA' hT
      by_contra hnot
      obtain ⟨w, hwS', hwT⟩ := (hacc S' T).1 hT
      have hwS : ¬ ∀ i, (i, w i) ∈ S := fun h => hnot ((hacc S T).2 ⟨w, h, hwT⟩)
      rw [not_forall] at hwS
      obtain ⟨i, hi⟩ := hwS
      have hc := hC w i
      have hsub : cset P w i ⊆ A ∪ B0 := by
        intro τ hτ
        obtain ⟨hτP, hcov⟩ := Finset.mem_filter.1 hτ
        have hacc' : accept S' τ := (hacc S' τ).2 ⟨w, hwS', hcov.1⟩
        have hnacc : ¬ accept S τ := by
          intro h
          obtain ⟨v, hvS, hvτ⟩ := (hacc S τ).1 h
          have hne : v i ≠ w i := fun e => hi (by rw [← e]; exact hvS i)
          have hvi : v i = !w i := by
            cases hv : v i <;> cases hw : w i <;> simp_all
          exact hcov.2 (by rw [← hvi]; exact hvτ i)
        by_cases hτY : τ ∈ Y
        · exact Finset.mem_union_right _ (hB0 τ hτY hnacc)
        · exact Finset.mem_union_left _ (hA' τ hτP hacc' hτY)
      have h7 := Finset.card_le_card hsub
      have h8 := Finset.card_union_le A B0
      omega
    constructor
    · rintro ⟨S', ⟨A, B, hA, hB, hA', -⟩, hT⟩
      exact key _ (fun τ hτY hn => mem_sdiff_g.2 ⟨hτY, fun h => hn (Finset.mem_filter.1 h).2⟩)
        h2 S' A B hA hB hA' hT
    · intro hT
      exact ⟨S, ⟨_, _, h1, h2,
        fun τ hτP hacc' hτY => mem_sdiff_g.2 ⟨Finset.mem_filter.2 ⟨hτP, hacc'⟩, hτY⟩,
        fun τ hτY hn => mem_sdiff_g.2 ⟨hτY, fun h => hn (Finset.mem_filter.1 h).2⟩⟩, hT⟩

private theorem comb : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ (k : Nat), 2 ≤ k → ∀ (accept : Msk k → Msk k → Prop),
    (∀ S T, accept S T ↔ ∃ word : Fin k → Bool, (∀ i, (i,word i) ∈ S) ∧ (∀ i, (i,word i) ∈ T)) →
    let fits := fun (s loss gain : Nat) => ∃ P : Finset (Msk k), P.card ≤ s ∧
          ∃ read : Finset (Msk k) → Msk k → Prop, ∀ S : Msk k,
            let truth := P.filter (fun test => accept S test)
            ∀ Y : Finset (Msk k), Y ⊆ P → (truth \ Y).card ≤ loss → (Y \ truth).card ≤ gain →
              ∀ T : Msk k, read Y T ↔ accept S T
    ∀ loss gain : Nat,
          let t := loss+gain+1
          ((∃ s, fits s loss gain) ↔ t ≤ 2^(k-1)) ∧
          (t ≤ k → ∀ s, fits s loss gain ↔ 2*k*t ≤ s) ∧
          ∀ h z : Nat, 2 ≤ h → h ≤ k → z ≤ Nat.choose (k-1) (h-1) →
            t = (Finset.range (h-1)).sum (fun a => Nat.choose (k-1) a) + z →
            let n := (Finset.range h).sum (fun a =>
              if a = 0 then 0 else 2^a * Nat.choose k a)
            (∀ s, fits s loss gain → h*n + 2^h*k*z ≤ h*s) ∧
            fits (n + 2^h*((k*z+h-1)/h)) loss gain ∧
            (h ∣ k*z → ∀ s, fits s loss gain ↔ n + 2^h*(k*z/h) ≤ s)) := by
  intro k hk accept hacc fits loss gain t
  have hfit : ∀ s, fits s loss gain ↔ ∃ P : Finset (Msk k), P.card ≤ s ∧ Crit P t :=
    fun s => fits_iff k accept hacc s loss gain
  have ht1 : 1 ≤ t := Nat.le_add_left 1 _
  clear_value fits t
  have hk1 : 1 ≤ k := by omega
  have mono : ∀ s s', s ≤ s' → fits s loss gain → fits s' loss gain := by
    intro s s' hss h
    rw [hfit] at h ⊢
    obtain ⟨P, hP, hC⟩ := h
    exact ⟨P, hP.trans hss, hC⟩
  have hlow : ∀ h z s, 2 ≤ h → h ≤ k →
      t = (Finset.range (h-1)).sum (fun a => Nat.choose (k-1) a) + z → fits s loss gain →
      h * (∑ a ∈ Finset.range h, if a = 0 then 0 else 2 ^ a * k.choose a) + 2 ^ h * k * z
        ≤ h * s := by
    intro h z s h2 hhk ht hf
    rw [hfit] at hf
    obtain ⟨P, hP, hC⟩ := hf
    have := lowerF hk1 h2 hhk ht P hC
    exact le_trans this (Nat.mul_le_mul_left _ hP)
  have hup : ∀ h z, 2 ≤ h → h ≤ k → z ≤ Nat.choose (k-1) (h-1) →
      t = (Finset.range (h-1)).sum (fun a => Nat.choose (k-1) a) + z →
      fits ((∑ a ∈ Finset.range h, if a = 0 then 0 else 2 ^ a * k.choose a)
        + 2 ^ h * ((k * z + h - 1) / h)) loss gain := by
    intro h z h2 hhk hz ht
    rw [hfit]
    have hchoose : k * (k-1).choose (h-1) = h * k.choose h := by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
      rw [Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.add_one_mul_choose_eq, mul_comm]
    have hkz : k * z ≤ h * k.choose h := by
      rw [← hchoose]
      exact Nat.mul_le_mul_left _ hz
    have hNle : (k * z + h - 1) / h ≤ k.choose h := by
      have h3 : (k * z + h - 1) / h < k.choose h + 1 := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]
        have : (k.choose h + 1) * h = h * k.choose h + h := by ring
        omega
      omega
    have hNge : k * z ≤ h * ((k * z + h - 1) / h) := by
      have h3 := Nat.div_add_mod (k * z + h - 1) h
      have h4 := Nat.mod_lt (k * z + h - 1) (show 0 < h by omega)
      omega
    obtain ⟨F, hFh, hFc, hFd⟩ := exists_family k h _ z hNle hNge
    have hdisj : Disjoint (Low k h) F := by
      rw [Finset.disjoint_left]
      intro U hU hUF
      have h3 := (Finset.mem_filter.1 hU).2.2
      have h4 := hFh U hUF
      omega
    obtain ⟨P, hP, hC⟩ := upper (Low k h ∪ F) t (fun i => by
      have h3 := deg_Low k h (by omega) i
      have h4 := hFd i
      have h5 : deg (Low k h ∪ F) i = deg (Low k h) i + deg F i := by
        unfold deg
        rw [Finset.filter_union, Finset.card_union_of_disjoint
          (Finset.disjoint_filter_filter hdisj)]
      omega)
    refine ⟨P, ?_, hC⟩
    rw [Finset.sum_union hdisj] at hP
    have e1 : ∑ U ∈ Low k h, 2 ^ U.card
        = ∑ a ∈ Finset.range h, if a = 0 then 0 else 2 ^ a * k.choose a := by
      unfold Low
      rw [Finset.sum_filter, sum_low k h (by omega) (fun a => 2 ^ a)]
      apply Finset.sum_congr rfl
      intro a _
      by_cases h0 : a = 0
      · rw [if_pos h0, if_pos h0]
      · rw [if_neg h0, if_neg h0, mul_comm]
    have e2 : ∑ U ∈ F, 2 ^ U.card = 2 ^ h * ((k * z + h - 1) / h) := by
      rw [Finset.sum_congr rfl (fun U hU => by rw [hFh U hU]), Finset.sum_const, hFc, smul_eq_mul,
        mul_comm]
    rw [e1, e2] at hP
    exact hP
  have hsum2 : (∑ a ∈ Finset.range 2, if a = 0 then 0 else 2 ^ a * k.choose a) = 2 * k := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, if_pos rfl, if_neg (by decide),
      Nat.choose_one_right]
    omega
  have hsum1 : (Finset.range (2 - 1)).sum (fun a => Nat.choose (k-1) a) = 1 := by
    rw [show 2 - 1 = 1 from rfl, Finset.sum_range_one, Nat.choose_zero_right]
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · rintro ⟨s, hf⟩
      rw [hfit] at hf
      obtain ⟨P, -, hC⟩ := hf
      have h3 := hC (fun _ => false) ⟨0, by omega⟩
      have h4 := cset_le P (fun _ => false) ⟨0, by omega⟩
      omega
    · intro ht
      obtain ⟨P, hP, hC⟩ := upper (Low k (k + 1)) t (fun i => by
        have h3 := deg_Low k (k + 1) le_rfl i
        have h4 := Nat.sum_range_choose (k - 1)
        rw [show k - 1 + 1 = k by omega] at h4
        rw [Nat.add_sub_cancel, h4] at h3
        omega)
      exact ⟨_, (hfit _).2 ⟨P, hP, hC⟩⟩
  · intro htk s
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    constructor
    · intro hf
      have h3 := hlow 2 t' s le_rfl hk (by rw [hsum1]; omega) hf
      rw [hsum2] at h3
      nlinarith
    · intro hs
      apply mono (2 * k * (t' + 1)) s hs
      by_cases hpar : 2 ∣ k * t'
      · have h3 := hup 2 t' le_rfl hk (by
          rw [show 2 - 1 = 1 from rfl, Nat.choose_one_right]
          omega) (by rw [hsum1]; omega)
        rw [hsum2] at h3
        have e : 2 * k * (t' + 1) = 2 * k + 2 ^ 2 * ((k * t' + 2 - 1) / 2) := by
          obtain ⟨q, hq⟩ := hpar
          rw [hq]
          have : 2 * k * (t' + 1) = 2 * k + 2 * (k * t') := by ring
          rw [this, hq]
          omega
        rw [e]
        exact h3
      · have hmm := Nat.mul_mod k t' 2
        have hodd : k % 2 = 1 ∧ t' % 2 = 1 := by
          have h3 : (k * t') % 2 = 1 := by omega
          rcases Nat.mod_two_eq_zero_or_one k with hk2 | hk2 <;>
            rcases Nat.mod_two_eq_zero_or_one t' with ht2 | ht2 <;>
            simp [hk2, ht2] at hmm <;> omega
        have hev : (k * (t' + 1)) % 2 = 0 := by
          rw [Nat.mul_mod]
          have : (t' + 1) % 2 = 0 := by omega
          rw [this, mul_zero]
          omega
        have hNle : k * (t' + 1) / 2 ≤ k.choose 2 := by
          rw [Nat.choose_two_right]
          apply Nat.div_le_div_right
          apply Nat.mul_le_mul_left
          omega
        obtain ⟨F, hFh, hFc, hFd⟩ := exists_family k 2 (k * (t' + 1) / 2) (t' + 1) hNle
          (by omega)
        obtain ⟨P, hP, hC⟩ := upper F (t' + 1) hFd
        rw [hfit]
        refine ⟨P, ?_, hC⟩
        rw [Finset.sum_congr rfl (fun U hU => by rw [hFh U hU]), Finset.sum_const, hFc, smul_eq_mul]
          at hP
        rw [mul_assoc]
        omega
  · intro h z h2 hhk hz ht n
    have hn : n = ∑ a ∈ Finset.range h, if a = 0 then 0 else 2 ^ a * k.choose a := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases h0 : a = 0
      · rw [if_pos h0, if_pos h0]
      · rw [if_neg h0, if_neg h0]
    clear_value n
    subst hn
    refine ⟨fun s hf => hlow h z s h2 hhk ht hf, hup h z h2 hhk hz ht, ?_⟩
    intro hdvd s
    obtain ⟨q, hq⟩ := hdvd
    have hq1 : k * z / h = q := by
      rw [hq]
      exact Nat.mul_div_cancel_left _ (by omega)
    have hq2 : (k * z + h - 1) / h = q := by
      rw [hq]
      apply Nat.div_eq_of_lt_le
      · rw [mul_comm]
        omega
      · rw [Nat.add_mul, one_mul, mul_comm]
        omega
    rw [hq1]
    constructor
    · intro hf
      have h3 := hlow h z s h2 hhk ht hf
      have e : h * (∑ a ∈ Finset.range h, if a = 0 then 0 else 2 ^ a * k.choose a)
          + 2 ^ h * k * z
          = h * ((∑ a ∈ Finset.range h, if a = 0 then 0 else 2 ^ a * k.choose a) + 2 ^ h * q) := by
        rw [mul_assoc, hq]
        ring
      rw [e] at h3
      exact Nat.le_of_mul_le_mul_left h3 (by omega)
    · intro hs
      have h3 := hup h z h2 hhk hz ht
      rw [hq2] at h3
      exact mono _ _ hs h3

private def optO {X : Type} (cover : X → Prop) (old : X → ℕ) (C : X) : Prop :=
  cover C ∧ ∀ D, cover D → (old C : ℤ) ≤ (old D : ℤ)

private def pert {X : Type} {m : Nat} (vf vt : X → Finset (Fin m)) (d : Fin m × Bool → ℤ) (C : X) : ℤ :=
  (vf C).sum (fun i => d (i,false)) + (vt C).sum (fun i => d (i,true))

private def costN {X : Type} {m : Nat} (old : X → ℕ) (vf vt : X → Finset (Fin m)) (B : ℕ)
    (d : Fin m × Bool → ℤ) (C : X) : ℤ :=
  (B : ℤ) * (old C : ℤ) + (vf C).sum (fun i => d (i,false)) + (vt C).sum (fun i => d (i,true))

private def optN {X : Type} {m : Nat} (cover : X → Prop) (old : X → ℕ) (vf vt : X → Finset (Fin m))
    (B : ℕ) (d : Fin m × Bool → ℤ) (C : X) : Prop :=
  cover C ∧ ∀ D, cover D → costN old vf vt B d C ≤ costN old vf vt B d D

private def encP {m k : Nat} (name : (Fin k × Bool) ↪ Fin m) (K : Bool → Finset (Fin m)) (b : Bool)
    (S : Finset (Fin k × Bool)) (e : Finset (Fin m)) : Prop :=
  (∀ j ∈ e, (∃ u ∈ S, name u = j) ∨ j ∈ K b) ∧
    ∀ i : Fin k, ¬ (name (i,false) ∈ e ∧ name (i,true) ∈ e)

private lemma costN_eq {X : Type} {m : Nat} (old : X → ℕ) (vf vt : X → Finset (Fin m)) (B : ℕ)
    (d : Fin m × Bool → ℤ) (C : X) :
    costN old vf vt B d C = (B : ℤ) * (old C : ℤ) + pert vf vt d C := by
  unfold costN pert
  ring

private lemma pert_same {X : Type} {m : Nat} (vf vt : X → Finset (Fin m)) (d : Fin m × Bool → ℤ) (C : X)
    (h : vt C = vf C) : pert vf vt d C = ∑ i ∈ vf C, (d (i,false) + d (i,true)) := by
  unfold pert
  rw [h, ← Finset.sum_add_distrib]

private lemma pert_compl {X : Type} {m : Nat} (vf vt : X → Finset (Fin m)) (d : Fin m × Bool → ℤ) (C : X)
    (h : vt C = (vf C)ᶜ) :
    pert vf vt d C = ∑ i ∈ vf C, (d (i,false) - d (i,true)) + ∑ i, d (i,true) := by
  unfold pert
  rw [h, Finset.sum_sub_distrib]
  have := Finset.sum_add_sum_compl (vf C) (fun i => d (i,true))
  linarith

private lemma nocompl {m : Nat} (hm : 0 < m) (x : Finset (Fin m)) : x ≠ xᶜ := by
  intro h
  have h1 : (⟨0, hm⟩ : Fin m) ∈ x ↔ (⟨0, hm⟩ : Fin m) ∈ xᶜ := by rw [← h]
  rw [Finset.mem_compl] at h1
  tauto

private lemma sel_char {X : Type} {m : Nat} (hm : 0 < m) (cover : X → Prop) (old : X → ℕ)
    (vf vt : X → Finset (Fin m)) (B : ℕ) (d : Fin m × Bool → ℤ)
    (H1 : ∀ C, optO cover old C → vt C = vf C ∨ vt C = (vf C)ᶜ)
    (H2s : ∀ x : Finset (Fin m), ∃ C, optO cover old C ∧ vf C = x ∧ vt C = x)
    (H2c : ∀ x : Finset (Fin m), ∃ C, optO cover old C ∧ vf C = x ∧ vt C = xᶜ)
    (ha : ∀ i, 0 ≤ d (i,false) + d (i,true)) (hc : ∀ i, 0 ≤ d (i,false) - d (i,true))
    (hsum : ∑ i, d (i,true) = 0)
    (P1 : ∀ C, optN cover old vf vt B d C → optO cover old C ∧ pert vf vt d C = 0)
    (P2 : ∀ C, optO cover old C → pert vf vt d C = 0 → optN cover old vf vt B d C)
    (Zs Zc : Finset (Fin m)) (hZs : ∀ i, i ∈ Zs ↔ d (i,false) + d (i,true) = 0)
    (hZc : ∀ i, i ∈ Zc ↔ d (i,false) - d (i,true) = 0)
    (sel : Finset (Finset (Fin m) × Finset (Fin m)))
    (hsel : ∀ q, q ∈ sel ↔ ∃ C, optN cover old vf vt B d C ∧ (vf C, vt C) = q) :
    sel = Zs.powerset.image (fun x => (x, x)) ∪ Zc.powerset.image (fun x => (x, xᶜ)) ∧
      sel.card = 2 ^ Zs.card + 2 ^ Zc.card := by
  have hEq : sel = Zs.powerset.image (fun x => (x, x)) ∪ Zc.powerset.image (fun x => (x, xᶜ)) := by
    ext q
    rw [hsel, Finset.mem_union, Finset.mem_image, Finset.mem_image]
    constructor
    · rintro ⟨C, hC, rfl⟩
      obtain ⟨hO, hp⟩ := P1 C hC
      rcases H1 C hO with h | h
      · left
        rw [pert_same vf vt d C h] at hp
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => ha i)).1 hp
        refine ⟨vf C, Finset.mem_powerset.2 (fun i hi => (hZs i).2 (h0 i hi)), ?_⟩
        rw [h]
      · right
        rw [pert_compl vf vt d C h, hsum, add_zero] at hp
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hc i)).1 hp
        refine ⟨vf C, Finset.mem_powerset.2 (fun i hi => (hZc i).2 (h0 i hi)), ?_⟩
        rw [h]
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · obtain ⟨C, hC, hf, ht⟩ := H2s x
        refine ⟨C, P2 C hC ?_, by rw [hf, ht]⟩
        rw [pert_same vf vt d C (by rw [hf, ht]), hf]
        exact Finset.sum_eq_zero (fun i hi => (hZs i).1 (Finset.mem_powerset.1 hx hi))
      · obtain ⟨C, hC, hf, ht⟩ := H2c x
        refine ⟨C, P2 C hC ?_, by rw [hf, ht]⟩
        rw [pert_compl vf vt d C (by rw [hf, ht]), hsum, add_zero, hf]
        exact Finset.sum_eq_zero (fun i hi => (hZc i).1 (Finset.mem_powerset.1 hx hi))
  refine ⟨hEq, ?_⟩
  rw [hEq, Finset.card_union_of_disjoint, Finset.card_image_of_injective,
    Finset.card_image_of_injective, Finset.card_powerset, Finset.card_powerset]
  · intro x y h
    exact (Prod.ext_iff.1 h).1
  · intro x y h
    exact (Prod.ext_iff.1 h).1
  · rw [Finset.disjoint_left]
    intro q hq1 hq2
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hq1
    obtain ⟨y, _, hy⟩ := Finset.mem_image.1 hq2
    have h1 := (Prod.ext_iff.1 hy).1
    have h2 := (Prod.ext_iff.1 hy).2
    simp only at h1 h2
    rw [h1] at h2
    exact nocompl hm x h2.symm

private lemma encP_of {m k : Nat} (name : (Fin k × Bool) ↪ Fin m) (K : Bool → Finset (Fin m)) (b : Bool)
    (hKn : ∀ b u, name u ∉ K b) (S : Finset (Fin k × Bool)) (word : Fin k → Bool)
    (hS : ∀ i, (i, word i) ∈ S) (e : Finset (Fin m))
    (he : ∀ j ∈ e, (∃ i, name (i, word i) = j) ∨ j ∈ K b) : encP name K b S e := by
  refine ⟨?_, ?_⟩
  · intro j hj
    rcases he j hj with ⟨i, hi⟩ | h
    · exact Or.inl ⟨(i, word i), hS i, hi⟩
    · exact Or.inr h
  · rintro i ⟨h1, h2⟩
    rcases he _ h1 with ⟨i1, hi1⟩ | h
    · rcases he _ h2 with ⟨i2, hi2⟩ | h'
      · have e1 := name.injective hi1
        have e2 := name.injective hi2
        have a1 := (Prod.ext_iff.1 e1).1
        have a2 := (Prod.ext_iff.1 e1).2
        have b1 := (Prod.ext_iff.1 e2).1
        have b2 := (Prod.ext_iff.1 e2).2
        simp only at a1 a2 b1 b2
        rw [a1] at a2
        rw [b1] at b2
        rw [a2] at b2
        exact absurd b2 (by decide)
      · exact hKn b _ h'
    · exact hKn b _ h

private lemma word_cover {m k : Nat} (name : (Fin k × Bool) ↪ Fin m) (Z : Finset (Fin m))
    (hno : ∀ i : Fin k, ¬ (name (i,false) ∈ Z ∧ name (i,true) ∈ Z)) :
    ∃ β : Fin k → Bool, ∀ u : Fin k × Bool, name u ∈ Z → u.2 = β u.1 := by
  refine ⟨fun i => decide (name (i, true) ∈ Z), ?_⟩
  rintro ⟨i, b⟩ hu
  cases b
  · have : name (i, true) ∉ Z := fun h => hno i ⟨hu, h⟩
    simp [this]
  · simp [hu]

private lemma pair_props {m k : Nat} (name : (Fin k × Bool) ↪ Fin m) (K : Bool → Finset (Fin m))
    (b : Bool) (S : Finset (Fin k × Bool)) (Z : Finset (Fin m))
    (hZ : ∀ e : Finset (Fin m), e ⊆ Z → e.card = 2 → encP name K b S e) (h2 : 2 ≤ Z.card) :
    (∀ j ∈ Z, (∃ u ∈ S, name u = j) ∨ j ∈ K b) ∧
      (∀ i : Fin k, ¬ (name (i,false) ∈ Z ∧ name (i,true) ∈ Z)) := by
  refine ⟨?_, ?_⟩
  · intro j hj
    obtain ⟨j', hj'Z, hne⟩ := Finset.exists_mem_ne (show 1 < Z.card by omega) j
    have hsub : ({j, j'} : Finset (Fin m)) ⊆ Z := by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hj
      · rw [Finset.mem_singleton.1 hx]
        exact hj'Z
    exact (hZ _ hsub (Finset.card_pair hne.symm)).1 j (Finset.mem_insert_self _ _)
  · rintro i ⟨h1, h3⟩
    have hne : name (i, false) ≠ name (i, true) := by
      intro h
      have := name.injective h
      exact Bool.false_ne_true (Prod.ext_iff.1 this).2
    have hsub : ({name (i, false), name (i, true)} : Finset (Fin m)) ⊆ Z := by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact h1
      · rw [Finset.mem_singleton.1 hx]
        exact h3
    exact (hZ _ hsub (Finset.card_pair hne)).2 i
      ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩

private lemma size_le {m k dd : Nat} (name : (Fin k × Bool) ↪ Fin m) (K : Bool → Finset (Fin m))
    (b : Bool) (hKc : ∀ b, (K b).card = dd) (S : Finset (Fin k × Bool)) (Z : Finset (Fin m))
    (h1 : ∀ j ∈ Z, (∃ u ∈ S, name u = j) ∨ j ∈ K b)
    (h2 : ∀ i : Fin k, ¬ (name (i,false) ∈ Z ∧ name (i,true) ∈ Z)) : Z.card ≤ k + dd := by
  obtain ⟨β, hβ⟩ := word_cover name Z h2
  have hsub : Z ⊆ (Finset.univ.image (fun i : Fin k => name (i, β i))) ∪ K b := by
    intro j hj
    rcases h1 j hj with ⟨u, _, hu⟩ | h
    · apply Finset.mem_union_left
      refine Finset.mem_image.2 ⟨u.1, Finset.mem_univ _, ?_⟩
      rw [← hβ u (by rw [hu]; exact hj)]
      exact hu
    · exact Finset.mem_union_right _ h
  have h3 := Finset.card_le_card hsub
  have h4 := Finset.card_union_le (Finset.univ.image (fun i : Fin k => name (i, β i))) (K b)
  have h5 : (Finset.univ.image (fun i : Fin k => name (i, β i))).card ≤ k := by
    have := Finset.card_image_le (s := (Finset.univ : Finset (Fin k)))
      (f := fun i : Fin k => name (i, β i))
    rwa [Finset.card_univ, Fintype.card_fin] at this
  have h6 := hKc b
  omega

private lemma dirBack {X : Type} {m k dd : Nat} (hm : m = 2*k + 2*dd) (hk : 2 ≤ k)
    (cover : X → Prop) (old : X → ℕ) (vf vt : X → Finset (Fin m))
    (H1 : ∀ C, optO cover old C → vt C = vf C ∨ vt C = (vf C)ᶜ)
    (H2s : ∀ x : Finset (Fin m), ∃ C, optO cover old C ∧ vf C = x ∧ vt C = x)
    (H2c : ∀ x : Finset (Fin m), ∃ C, optO cover old C ∧ vf C = x ∧ vt C = xᶜ)
    (name : (Fin k × Bool) ↪ Fin m) (K : Bool → Finset (Fin m))
    (hKc : ∀ b, (K b).card = dd) (hKn : ∀ b u, name u ∉ K b)
    (hKK : ∀ j, j ∈ K false → j ∉ K true)
    (S T : Finset (Fin k × Bool)) (word : Fin k → Bool)
    (hS : ∀ i, (i, word i) ∈ S) (hT : ∀ i, (i, word i) ∈ T) :
    ∃ d : Fin m × Bool → ℤ, (∀ u, (d u).natAbs ≤ 1) ∧
      (∀ N : Finset (Fin m × Bool), (∀ u ∈ N, d u ≠ 0) → N.card ≤ m - (k+dd) + 3*dd) ∧
      (∀ C, optN cover old vf vt (dd+1) d C → optO cover old C) ∧
      ∀ sel : Finset (Finset (Fin m) × Finset (Fin m)),
        (∀ q, q ∈ sel ↔ ∃ C, optN cover old vf vt (dd+1) d C ∧ (vf C, vt C) = q) →
        (∅,∅) ∈ sel ∧ (∅, Finset.univ) ∈ sel ∧ 2*2^(k+dd) ≤ sel.card ∧ sel.card ≤ 2*2^(k+dd) ∧
        ∀ e : Finset (Fin m), e.card = 2 →
          ((e,e) ∈ sel → encP name K false S e) ∧ ((e, eᶜ) ∈ sel → encP name K true T e) := by
  have hm0 : 0 < m := by omega
  obtain ⟨Z0, hZ0def⟩ : ∃ Z0 : Finset (Fin m),
      Z0 = Finset.univ.image (fun i : Fin k => name (i, word i)) := ⟨_, rfl⟩
  have hZ0 : ∀ j, j ∈ Z0 ↔ ∃ i, name (i, word i) = j := by
    intro j
    rw [hZ0def, Finset.mem_image]
    simp only [Finset.mem_univ, true_and]
  have hZ0card : Z0.card = k := by
    rw [hZ0def, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
    intro i i' h
    exact (Prod.ext_iff.1 (name.injective h)).1
  have hZ0K : ∀ b j, j ∈ Z0 → j ∉ K b := by
    intro b j hj
    obtain ⟨i, rfl⟩ := (hZ0 j).1 hj
    exact hKn b _
  obtain ⟨d, hd⟩ : ∃ d : Fin m × Bool → ℤ, ∀ j, d (j,false) = (if j ∈ Z0 then 0 else 1) ∧
      d (j,true) = (if j ∈ K true then 1 else if j ∈ K false then -1 else 0) :=
    ⟨fun u => bif u.2 then (if u.1 ∈ K true then 1 else if u.1 ∈ K false then -1 else 0)
      else (if u.1 ∈ Z0 then 0 else 1), fun j => ⟨rfl, rfl⟩⟩
  have hcase : ∀ j, (j ∈ Z0 ∧ j ∉ K false ∧ j ∉ K true ∧ d (j,false) = 0 ∧ d (j,true) = 0) ∨
      (j ∉ Z0 ∧ j ∈ K false ∧ j ∉ K true ∧ d (j,false) = 1 ∧ d (j,true) = -1) ∨
      (j ∉ Z0 ∧ j ∉ K false ∧ j ∈ K true ∧ d (j,false) = 1 ∧ d (j,true) = 1) ∨
      (j ∉ Z0 ∧ j ∉ K false ∧ j ∉ K true ∧ d (j,false) = 1 ∧ d (j,true) = 0) := by
    intro j
    rw [(hd j).1, (hd j).2]
    by_cases h0 : j ∈ Z0
    · left
      exact ⟨h0, hZ0K false j h0, hZ0K true j h0, if_pos h0,
        by rw [if_neg (hZ0K true j h0), if_neg (hZ0K false j h0)]⟩
    · by_cases h1 : j ∈ K false
      · right; left
        exact ⟨h0, h1, hKK j h1, if_neg h0, by rw [if_neg (hKK j h1), if_pos h1]⟩
      · by_cases h2 : j ∈ K true
        · right; right; left
          exact ⟨h0, h1, h2, if_neg h0, if_pos h2⟩
        · right; right; right
          exact ⟨h0, h1, h2, if_neg h0, by rw [if_neg h2, if_neg h1]⟩
  have ha : ∀ i, 0 ≤ d (i,false) + d (i,true) := by
    intro i
    rcases hcase i with ⟨-,-,-,e1,e2⟩ | ⟨-,-,-,e1,e2⟩ | ⟨-,-,-,e1,e2⟩ | ⟨-,-,-,e1,e2⟩ <;> omega
  have hc : ∀ i, 0 ≤ d (i,false) - d (i,true) := by
    intro i
    rcases hcase i with ⟨-,-,-,e1,e2⟩ | ⟨-,-,-,e1,e2⟩ | ⟨-,-,-,e1,e2⟩ | ⟨-,-,-,e1,e2⟩ <;> omega
  have hZs : ∀ i, i ∈ Z0 ∪ K false ↔ d (i,false) + d (i,true) = 0 := by
    intro i
    rw [Finset.mem_union]
    rcases hcase i with ⟨h0,h1,h2,e1,e2⟩ | ⟨h0,h1,h2,e1,e2⟩ | ⟨h0,h1,h2,e1,e2⟩ | ⟨h0,h1,h2,e1,e2⟩ <;>
      constructor <;> intro h <;> first | omega | tauto
  have hZc : ∀ i, i ∈ Z0 ∪ K true ↔ d (i,false) - d (i,true) = 0 := by
    intro i
    rw [Finset.mem_union]
    rcases hcase i with ⟨h0,h1,h2,e1,e2⟩ | ⟨h0,h1,h2,e1,e2⟩ | ⟨h0,h1,h2,e1,e2⟩ | ⟨h0,h1,h2,e1,e2⟩ <;>
      constructor <;> intro h <;> first | omega | tauto
  have hsum : ∑ i, d (i,true) = 0 := by
    have h1 : ∀ i, d (i,true) = (if i ∈ K true then (1:ℤ) else 0)
        - (if i ∈ K false then (1:ℤ) else 0) := by
      intro i
      rcases hcase i with ⟨h0,h1,h2,e1,e2⟩ | ⟨h0,h1,h2,e1,e2⟩ | ⟨h0,h1,h2,e1,e2⟩ | ⟨h0,h1,h2,e1,e2⟩ <;>
        rw [e2] <;> simp [h1, h2]
    have h2 : ∀ s : Finset (Fin m), ∑ i, (if i ∈ s then (1:ℤ) else 0) = s.card := by
      intro s
      simp
    rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_sub_distrib, h2, h2, hKc, hKc, sub_self]
  have hlb : ∀ s : Finset (Fin m), -(dd:ℤ) ≤ ∑ i ∈ s, d (i,true) := by
    intro s
    have h1 : ∑ i ∈ s, (if i ∈ K false then (-1:ℤ) else 0) ≤ ∑ i ∈ s, d (i,true) :=
      Finset.sum_le_sum (fun i _ => by
        rcases hcase i with ⟨h0,h1,h2,e1,e2⟩ | ⟨h0,h1,h2,e1,e2⟩ | ⟨h0,h1,h2,e1,e2⟩ | ⟨h0,h1,h2,e1,e2⟩ <;>
          rw [e2] <;> simp [h1])
    have h2 : ∑ i ∈ s, (if i ∈ K false then (-1:ℤ) else 0) = -((s ∩ K false).card : ℤ) := by
      rw [Finset.sum_ite_mem, Finset.sum_const]
      simp
    have h3 : ((s ∩ K false).card : ℤ) ≤ dd := by
      exact_mod_cast (Finset.card_le_card Finset.inter_subset_right).trans (hKc false).le
    linarith
  have hdf0 : ∀ s : Finset (Fin m), 0 ≤ ∑ i ∈ s, d (i,false) := fun s =>
    Finset.sum_nonneg (fun i _ => by
      rcases hcase i with ⟨-,-,-,e1,e2⟩ | ⟨-,-,-,e1,e2⟩ | ⟨-,-,-,e1,e2⟩ | ⟨-,-,-,e1,e2⟩ <;> omega)
  obtain ⟨C0, hC0, hC0f, hC0t⟩ := H2s ∅
  have hp0 : pert vf vt d C0 = 0 := by
    unfold pert
    rw [hC0f, hC0t]
    simp
  have hpo : ∀ C, optO cover old C → 0 ≤ pert vf vt d C := by
    intro C hC
    rcases H1 C hC with h | h
    · rw [pert_same vf vt d C h]
      exact Finset.sum_nonneg (fun i _ => ha i)
    · rw [pert_compl vf vt d C h, hsum, add_zero]
      exact Finset.sum_nonneg (fun i _ => hc i)
  have hpl : ∀ C, -(dd:ℤ) ≤ pert vf vt d C := by
    intro C
    unfold pert
    have h1 := hdf0 (vf C)
    have h2 := hlb (vt C)
    linarith
  have hOeq : ∀ C, cover C → (old C : ℤ) = old C0 → optO cover old C :=
    fun C hC h => ⟨hC, fun E hE => by rw [h]; exact hC0.2 E hE⟩
  have key : ∀ D, cover D →
      ((dd+1 : ℕ) : ℤ) * (old C0 : ℤ) ≤ costN old vf vt (dd+1) d D := by
    intro D hD
    rw [costN_eq]
    have hle := hC0.2 D hD
    by_cases heq : (old D : ℤ) = old C0
    · have := hpo D (hOeq D hD heq)
      rw [heq]
      linarith
    · have h1 : (old C0 : ℤ) + 1 ≤ old D := by omega
      have h2 := hpl D
      have h3 : ((dd:ℤ) + 1) * ((old C0 : ℤ) + 1) ≤ ((dd:ℤ) + 1) * (old D : ℤ) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      push_cast
      nlinarith
  have hcost0 : costN old vf vt (dd+1) d C0 = ((dd+1 : ℕ) : ℤ) * (old C0 : ℤ) := by
    rw [costN_eq, hp0, add_zero]
  have P1 : ∀ C, optN cover old vf vt (dd+1) d C → optO cover old C ∧ pert vf vt d C = 0 := by
    intro C hC
    have h1 := hC.2 C0 hC0.1
    rw [hcost0, costN_eq] at h1
    have h2 := hC0.2 C hC.1
    have h3 := hpl C
    push_cast at h1
    have heq : (old C : ℤ) = old C0 := by
      by_contra hne
      have h4 : (old C0 : ℤ) + 1 ≤ old C := by omega
      have h5 : ((dd:ℤ) + 1) * ((old C0 : ℤ) + 1) ≤ ((dd:ℤ) + 1) * (old C : ℤ) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
      nlinarith
    have hO := hOeq C hC.1 heq
    refine ⟨hO, ?_⟩
    have h5 := hpo C hO
    rw [heq] at h1
    linarith
  have P2 : ∀ C, optO cover old C → pert vf vt d C = 0 → optN cover old vf vt (dd+1) d C := by
    intro C hC hp
    refine ⟨hC.1, fun D hD => ?_⟩
    have heq : (old C : ℤ) = old C0 := le_antisymm (hC.2 C0 hC0.1) (hC0.2 C hC.1)
    rw [costN_eq, hp, add_zero, heq]
    exact key D hD
  refine ⟨d, ?_, ?_, fun C hC => (P1 C hC).1, ?_⟩
  · rintro ⟨j, b⟩
    cases b <;>
      rcases hcase j with ⟨-,-,-,e1,e2⟩ | ⟨-,-,-,e1,e2⟩ | ⟨-,-,-,e1,e2⟩ | ⟨-,-,-,e1,e2⟩ <;> omega
  · intro N hN
    have hsub : N ⊆ (Z0ᶜ.image (fun j => ((j,false) : Fin m × Bool))) ∪
        ((K false ∪ K true).image (fun j => ((j,true) : Fin m × Bool))) := by
      rintro ⟨j, b⟩ hu
      have hne := hN _ hu
      cases b
      · apply Finset.mem_union_left
        refine Finset.mem_image.2 ⟨j, Finset.mem_compl.2 (fun h0 => hne ?_), rfl⟩
        rcases hcase j with ⟨h0',-,-,e1,e2⟩ | ⟨h0',-,-,e1,e2⟩ | ⟨h0',-,-,e1,e2⟩ | ⟨h0',-,-,e1,e2⟩
        · exact e1
        · exact absurd h0 h0'
        · exact absurd h0 h0'
        · exact absurd h0 h0'
      · apply Finset.mem_union_right
        refine Finset.mem_image.2 ⟨j, ?_, rfl⟩
        rw [Finset.mem_union]
        rcases hcase j with ⟨-,h1,h2,e1,e2⟩ | ⟨-,h1,h2,e1,e2⟩ | ⟨-,h1,h2,e1,e2⟩ | ⟨-,h1,h2,e1,e2⟩
        · exact absurd e2 hne
        · exact Or.inl h1
        · exact Or.inr h2
        · exact absurd e2 hne
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (Z0ᶜ.image (fun j => ((j,false) : Fin m × Bool)))
      ((K false ∪ K true).image (fun j => ((j,true) : Fin m × Bool)))
    have h3 := Finset.card_image_le (s := Z0ᶜ) (f := fun j => ((j,false) : Fin m × Bool))
    have h4 := Finset.card_image_le (s := K false ∪ K true)
      (f := fun j => ((j,true) : Fin m × Bool))
    have h5 := Finset.card_union_le (K false) (K true)
    have h6 : Z0ᶜ.card = m - k := by rw [Finset.card_compl, Fintype.card_fin, hZ0card]
    have h7 := hKc false
    have h8 := hKc true
    omega
  · intro sel hsel
    obtain ⟨hEq, hcard⟩ := sel_char hm0 cover old vf vt (dd+1) d H1 H2s H2c ha hc hsum P1 P2
      (Z0 ∪ K false) (Z0 ∪ K true) hZs hZc sel hsel
    have hcs : (Z0 ∪ K false).card = k + dd := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_left.2 (fun j hj => hZ0K false j hj)),
        hZ0card, hKc]
    have hcc : (Z0 ∪ K true).card = k + dd := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_left.2 (fun j hj => hZ0K true j hj)),
        hZ0card, hKc]
    rw [hcs, hcc] at hcard
    refine ⟨?_, ?_, by omega, by omega, ?_⟩
    · rw [hEq]
      exact Finset.mem_union_left _
        (Finset.mem_image.2 ⟨∅, Finset.empty_mem_powerset _, rfl⟩)
    · rw [hEq]
      exact Finset.mem_union_right _
        (Finset.mem_image.2 ⟨∅, Finset.empty_mem_powerset _, by rw [Finset.compl_empty]⟩)
    · intro e _
      constructor
      · intro h
        rw [hEq, Finset.mem_union, Finset.mem_image, Finset.mem_image] at h
        rcases h with ⟨x, hx, hxe⟩ | ⟨x, hx, hxe⟩
        · have hxe1 : x = e := (Prod.ext_iff.1 hxe).1
          rw [hxe1] at hx
          apply encP_of name K false hKn S word hS e
          intro j hj
          rcases Finset.mem_union.1 (Finset.mem_powerset.1 hx hj) with h | h
          · exact Or.inl ((hZ0 j).1 h)
          · exact Or.inr h
        · exfalso
          have h1 : x = e := (Prod.ext_iff.1 hxe).1
          have h2 : xᶜ = e := (Prod.ext_iff.1 hxe).2
          rw [h1] at h2
          exact nocompl hm0 e h2.symm
      · intro h
        rw [hEq, Finset.mem_union, Finset.mem_image, Finset.mem_image] at h
        rcases h with ⟨x, hx, hxe⟩ | ⟨x, hx, hxe⟩
        · exfalso
          have h1 : x = e := (Prod.ext_iff.1 hxe).1
          have h2 : x = eᶜ := (Prod.ext_iff.1 hxe).2
          rw [h1] at h2
          exact nocompl hm0 e h2
        · have hxe1 : x = e := (Prod.ext_iff.1 hxe).1
          rw [hxe1] at hx
          apply encP_of name K true hKn T word hT e
          intro j hj
          rcases Finset.mem_union.1 (Finset.mem_powerset.1 hx hj) with h | h
          · exact Or.inl ((hZ0 j).1 h)
          · exact Or.inr h

private lemma dirFwd {X : Type} {m k dd : Nat} (hm : m = 2*k + 2*dd) (hk : 2 ≤ k)
    (cover : X → Prop) (old : X → ℕ) (vf vt : X → Finset (Fin m))
    (H1 : ∀ C, optO cover old C → vt C = vf C ∨ vt C = (vf C)ᶜ)
    (H2s : ∀ x : Finset (Fin m), ∃ C, optO cover old C ∧ vf C = x ∧ vt C = x)
    (H2c : ∀ x : Finset (Fin m), ∃ C, optO cover old C ∧ vf C = x ∧ vt C = xᶜ)
    (name : (Fin k × Bool) ↪ Fin m) (K : Bool → Finset (Fin m))
    (hKc : ∀ b, (K b).card = dd) (hKn : ∀ b u, name u ∉ K b)
    (hKK : ∀ j, j ∈ K false → j ∉ K true)
    (S T : Finset (Fin k × Bool)) (d : Fin m × Bool → ℤ)
    (hN : ∃ N : Finset (Fin m × Bool), (∀ u, d u ≠ 0 → u ∈ N) ∧ N.card ≤ m - (k+dd) + 3*dd)
    (hnew : ∀ C, optN cover old vf vt (dd+1) d C → optO cover old C)
    (sel : Finset (Finset (Fin m) × Finset (Fin m)))
    (hsel : ∀ q, q ∈ sel ↔ ∃ C, optN cover old vf vt (dd+1) d C ∧ (vf C, vt C) = q)
    (h1 : (∅,∅) ∈ sel) (h2 : (∅, Finset.univ) ∈ sel) (h3 : 2*2^(k+dd) ≤ sel.card)
    (h5 : ∀ e : Finset (Fin m), e.card = 2 →
          ((e,e) ∈ sel → encP name K false S e) ∧ ((e, eᶜ) ∈ sel → encP name K true T e)) :
    ∃ word : Fin k → Bool, (∀ i, (i, word i) ∈ S) ∧ (∀ i, (i, word i) ∈ T) := by
  have hm0 : 0 < m := by omega
  obtain ⟨C1, hC1N, hC1v⟩ := (hsel _).1 h1
  have hC1f : vf C1 = ∅ := (Prod.ext_iff.1 hC1v).1
  have hC1t : vt C1 = ∅ := (Prod.ext_iff.1 hC1v).2
  have hC1O := hnew C1 hC1N
  have hp1 : pert vf vt d C1 = 0 := by
    unfold pert
    rw [hC1f, hC1t]
    simp
  obtain ⟨C2, hC2N, hC2v⟩ := (hsel _).1 h2
  have hC2f : vf C2 = ∅ := (Prod.ext_iff.1 hC2v).1
  have hC2t : vt C2 = Finset.univ := (Prod.ext_iff.1 hC2v).2
  have hold : ∀ C, optO cover old C → (old C : ℤ) = old C1 :=
    fun C hC => le_antisymm (hC.2 C1 hC1O.1) (hC1O.2 C hC.1)
  have hcost1 : costN old vf vt (dd+1) d C1 = ((dd+1 : ℕ) : ℤ) * (old C1 : ℤ) := by
    rw [costN_eq, hp1, add_zero]
  have hpos : ∀ C, optO cover old C → 0 ≤ pert vf vt d C := by
    intro C hC
    have := hC1N.2 C hC.1
    rw [hcost1, costN_eq, hold C hC] at this
    linarith
  have P1 : ∀ C, optN cover old vf vt (dd+1) d C → optO cover old C ∧ pert vf vt d C = 0 := by
    intro C hC
    have hO := hnew C hC
    refine ⟨hO, ?_⟩
    have a := hC.2 C1 hC1N.1
    rw [hcost1, costN_eq, hold C hO] at a
    have b := hpos C hO
    linarith
  have P2 : ∀ C, optO cover old C → pert vf vt d C = 0 → optN cover old vf vt (dd+1) d C := by
    intro C hC hp
    refine ⟨hC.1, fun D hD => ?_⟩
    rw [costN_eq, hp, add_zero, hold C hC, ← hcost1]
    exact hC1N.2 D hD
  have hsum : ∑ i, d (i,true) = 0 := by
    have := (P1 C2 hC2N).2
    unfold pert at this
    rw [hC2f, hC2t] at this
    simpa using this
  have ha : ∀ i, 0 ≤ d (i,false) + d (i,true) := by
    intro i
    obtain ⟨C, hC, hf, ht⟩ := H2s {i}
    have := hpos C hC
    rw [pert_same vf vt d C (by rw [hf, ht]), hf, Finset.sum_singleton] at this
    exact this
  have hc : ∀ i, 0 ≤ d (i,false) - d (i,true) := by
    intro i
    obtain ⟨C, hC, hf, ht⟩ := H2c {i}
    have := hpos C hC
    rw [pert_compl vf vt d C (by rw [hf, ht]), hf, Finset.sum_singleton, hsum, add_zero] at this
    exact this
  obtain ⟨Zs, hZs⟩ : ∃ Zs : Finset (Fin m), ∀ i, i ∈ Zs ↔ d (i,false) + d (i,true) = 0 :=
    ⟨Finset.univ.filter (fun i => d (i,false) + d (i,true) = 0), fun i => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]⟩
  obtain ⟨Zc, hZc⟩ : ∃ Zc : Finset (Fin m), ∀ i, i ∈ Zc ↔ d (i,false) - d (i,true) = 0 :=
    ⟨Finset.univ.filter (fun i => d (i,false) - d (i,true) = 0), fun i => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]⟩
  obtain ⟨hEq, hcard⟩ := sel_char hm0 cover old vf vt (dd+1) d H1 H2s H2c ha hc hsum P1 P2
    Zs Zc hZs hZc sel hsel
  have hEs : ∀ e : Finset (Fin m), e ⊆ Zs → e.card = 2 → encP name K false S e :=
    fun e he hc2 => (h5 e hc2).1 (by
      rw [hEq]
      exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨e, Finset.mem_powerset.2 he, rfl⟩))
  have hEc : ∀ e : Finset (Fin m), e ⊆ Zc → e.card = 2 → encP name K true T e :=
    fun e he hc2 => (h5 e hc2).2 (by
      rw [hEq]
      exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨e, Finset.mem_powerset.2 he, rfl⟩))
  have hszs : Zs.card ≤ k + dd := by
    by_cases h : 2 ≤ Zs.card
    · obtain ⟨a1, a2⟩ := pair_props name K false S Zs hEs h
      exact size_le name K false hKc S Zs a1 a2
    · omega
  have hszc : Zc.card ≤ k + dd := by
    by_cases h : 2 ≤ Zc.card
    · obtain ⟨a1, a2⟩ := pair_props name K true T Zc hEc h
      exact size_le name K true hKc T Zc a1 a2
    · omega
  have pw : ∀ a, a ≤ k + dd → 2 ^ a ≤ 2 ^ (k+dd) :=
    fun a h => Nat.pow_le_pow_right (by norm_num) h
  have pw2 : ∀ a, a < k + dd → 2 * 2 ^ a ≤ 2 ^ (k+dd) := fun a h => by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show a + 1 ≤ k + dd by omega)
    rw [pow_succ] at this
    omega
  have hpp : 0 < 2 ^ (k + dd) := by positivity
  have hZsc : Zs.card = k + dd := by
    by_contra hne
    have h6 := pw2 Zs.card (by omega)
    have h7 := pw Zc.card hszc
    omega
  have hZcc : Zc.card = k + dd := by
    by_contra hne
    have h6 := pw2 Zc.card (by omega)
    have h7 := pw Zs.card hszs
    omega
  obtain ⟨s1, s2⟩ := pair_props name K false S Zs hEs (by omega)
  obtain ⟨c1, c2⟩ := pair_props name K true T Zc hEc (by omega)
  obtain ⟨N, hN1, hN2⟩ := hN
  have hA1 : ∀ j, j ∉ Zs ∩ Zc → d (j,false) ≠ 0 := by
    intro j hj h0
    apply hj
    have a := ha j
    have c := hc j
    rw [Finset.mem_inter, hZs, hZc]
    constructor <;> omega
  have hA2 : ∀ j, j ∈ Zs \ Zc ∪ Zc \ Zs → d (j,true) ≠ 0 := by
    intro j hj h0
    rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff, hZs, hZc] at hj
    omega
  have hsub : (Zs ∩ Zc)ᶜ.image (fun j => ((j,false) : Fin m × Bool)) ∪
      (Zs \ Zc ∪ Zc \ Zs).image (fun j => ((j,true) : Fin m × Bool)) ⊆ N := by
    intro u hu
    rcases Finset.mem_union.1 hu with h | h
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 h
      exact hN1 _ (hA1 j (Finset.mem_compl.1 hj))
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 h
      exact hN1 _ (hA2 j hj)
  have hd1 : Disjoint ((Zs ∩ Zc)ᶜ.image (fun j => ((j,false) : Fin m × Bool)))
      ((Zs \ Zc ∪ Zc \ Zs).image (fun j => ((j,true) : Fin m × Bool))) := by
    rw [Finset.disjoint_left]
    intro u hu hu'
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨j', _, hj'⟩ := Finset.mem_image.1 hu'
    exact Bool.false_ne_true (Prod.ext_iff.1 hj').2.symm
  have hd2 : Disjoint (Zs \ Zc) (Zc \ Zs) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact (Finset.mem_sdiff.1 hx).2 (Finset.mem_sdiff.1 hx').1
  have hi1 : Function.Injective (fun j : Fin m => ((j,false) : Fin m × Bool)) :=
    fun a b h => (Prod.ext_iff.1 h).1
  have hi2 : Function.Injective (fun j : Fin m => ((j,true) : Fin m × Bool)) :=
    fun a b h => (Prod.ext_iff.1 h).1
  have hcardU : ((Zs ∩ Zc)ᶜ.image (fun j => ((j,false) : Fin m × Bool)) ∪
      (Zs \ Zc ∪ Zc \ Zs).image (fun j => ((j,true) : Fin m × Bool))).card
      = (m - (Zs ∩ Zc).card) + ((Zs \ Zc).card + (Zc \ Zs).card) := by
    rw [Finset.card_union_of_disjoint hd1, Finset.card_image_of_injective _ hi1,
      Finset.card_image_of_injective _ hi2, Finset.card_compl, Fintype.card_fin,
      Finset.card_union_of_disjoint hd2]
  have e1 := Finset.card_sdiff_add_card_inter Zs Zc
  have e2 := Finset.card_sdiff_add_card_inter Zc Zs
  rw [Finset.inter_comm Zc Zs] at e2
  have hIle : (Zs ∩ Zc).card ≤ Zs.card := Finset.card_le_card Finset.inter_subset_left
  have hNge := Finset.card_le_card hsub
  rw [hcardU] at hNge
  have hIk : k ≤ (Zs ∩ Zc).card := by omega
  have hI1 : ∀ j ∈ Zs ∩ Zc, ∃ u, u ∈ S ∧ u ∈ T ∧ name u = j := by
    intro j hj
    obtain ⟨hjs, hjc⟩ := Finset.mem_inter.1 hj
    rcases s1 j hjs with ⟨u, hu, hue⟩ | h
    · rcases c1 j hjc with ⟨u', hu', hue'⟩ | h'
      · have huu : u' = u := name.injective (hue'.trans hue.symm)
        rw [huu] at hu'
        exact ⟨u, hu, hu', hue⟩
      · exact absurd h' (by rw [← hue]; exact hKn true u)
    · rcases c1 j hjc with ⟨u', hu', hue'⟩ | h'
      · exact absurd h (by rw [← hue']; exact hKn false u')
      · exact absurd h' (hKK j h)
  obtain ⟨β, hβ⟩ := word_cover name (Zs ∩ Zc)
    (fun i hi => s2 i ⟨(Finset.mem_inter.1 hi.1).1, (Finset.mem_inter.1 hi.2).1⟩)
  have hsubW : Zs ∩ Zc ⊆ Finset.univ.image (fun i : Fin k => name (i, β i)) := by
    intro j hj
    obtain ⟨u, _, _, hu⟩ := hI1 j hj
    refine Finset.mem_image.2 ⟨u.1, Finset.mem_univ _, ?_⟩
    rw [← hβ u (by rw [hu]; exact hj)]
    exact hu
  have hWcard : (Finset.univ.image (fun i : Fin k => name (i, β i))).card ≤ k := by
    have := Finset.card_image_le (s := (Finset.univ : Finset (Fin k)))
      (f := fun i : Fin k => name (i, β i))
    rwa [Finset.card_univ, Fintype.card_fin] at this
  have hIW := Finset.eq_of_subset_of_card_le hsubW (hWcard.trans hIk)
  have hall : ∀ i, (i, β i) ∈ S ∧ (i, β i) ∈ T := by
    intro i
    have hmem : name (i, β i) ∈ Zs ∩ Zc := by
      rw [hIW]
      exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩
    obtain ⟨u, huS, huT, hu⟩ := hI1 _ hmem
    have := name.injective hu
    rw [this] at huS huT
    exact ⟨huS, huT⟩
  exact ⟨β, fun i => (hall i).1, fun i => (hall i).2⟩

private def T : Fin 20 → Fin 10 × Fin 10 :=
  ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3),(1,4),(2,4),(0,5),(3,5),(1,6),(3,6),(0,7),(2,7),(4,5),(6,7),
    (0,8),(1,8),(2,9),(3,9)]

private def cnt8 (s : Fin 10 → Bool) : ℕ := ∑ r : Fin 8, (s (Fin.castLE (by decide) r)).toNat

private def memS (av σ : Bool) : Fin 10 → Bool :=
  ![(av || xor av σ), !(av && xor av σ), !(av && !(xor av σ)), !(!av && xor av σ), av, !av,
    xor av σ, !(xor av σ), !σ, σ]

set_option maxRecDepth 100000 in
private lemma gadB : ∀ q0 q1 q2 q3 a a' b b' g0 g1 : Bool,
    (∀ j : Fin 20, ![q0,q1,q2,q3,a,a',b,b',g0,g1] (T j).1 = true ∨
      ![q0,q1,q2,q3,a,a',b,b',g0,g1] (T j).2 = true) →
    5 ≤ cnt8 ![q0,q1,q2,q3,a,a',b,b',g0,g1] ∧
    (cnt8 ![q0,q1,q2,q3,a,a',b,b',g0,g1] = 5 → (g1 = false → a = b) ∧ (g0 = false → a = !b)) := by
  decide

set_option maxRecDepth 100000 in
private lemma gadC : ∀ av σ : Bool,
    (∀ j : Fin 20, memS av σ (T j).1 = true ∨ memS av σ (T j).2 = true) ∧
    cnt8 (memS av σ) = 5 ∧ memS av σ 4 = av ∧ memS av σ 6 = xor av σ ∧
    memS av σ 8 = !σ ∧ memS av σ 9 = σ := by
  decide

set_option maxRecDepth 100000 in
private lemma T_ne : ∀ j : Fin 20, (T j).1 ≠ (T j).2 := by decide

private lemma gadS (s : Fin 10 → Bool) (h : ∀ j : Fin 20, s (T j).1 = true ∨ s (T j).2 = true) :
    5 ≤ cnt8 s ∧ (cnt8 s = 5 → (s 9 = false → s 4 = s 6) ∧ (s 8 = false → s 4 = !s 6)) := by
  have hs : s = ![s 0, s 1, s 2, s 3, s 4, s 5, s 6, s 7, s 8, s 9] := by
    funext r
    fin_cases r <;> rfl
  have key := gadB (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9) (by
    rw [← hs]
    exact h)
  rw [← hs] at key
  exact key

private abbrev V (m : Nat) := (Fin m × Fin 8) ⊕ Fin 3

private def loc {m : Nat} (i : Fin m) (r : Fin 10) : V m :=
  if h : r.val < 8 then Sum.inl (i, ⟨r.val, h⟩) else Sum.inr ⟨r.val - 8, by omega⟩

private lemma loc_inj {m : Nat} (i : Fin m) : Function.Injective (loc i) := by
  intro a b h
  unfold loc at h
  by_cases h1 : a.val < 8 <;> by_cases h2 : b.val < 8
  · rw [dif_pos h1, dif_pos h2] at h
    exact Fin.ext (Fin.mk.inj (Prod.ext_iff.1 (Sum.inl.inj h)).2)
  · rw [dif_pos h1, dif_neg h2] at h
    exact absurd h (by simp)
  · rw [dif_neg h1, dif_pos h2] at h
    exact absurd h (by simp)
  · rw [dif_neg h1, dif_neg h2] at h
    have := Fin.mk.inj (Sum.inr.inj h)
    exact Fin.ext (by omega)

private lemma loc_cast {m : Nat} (i : Fin m) (r : Fin 8) :
    loc i (Fin.castLE (by decide) r) = Sum.inl (i, r) := by
  unfold loc
  rw [dif_pos (show (Fin.castLE (by decide : 8 ≤ 10) r).val < 8 from r.isLt)]
  rfl

private noncomputable def EV (m : Nat) : Finset (V m × V m) :=
  (Finset.univ : Finset (Fin m × Fin 20)).image
    (fun x => (loc x.1 (T x.2).1, loc x.1 (T x.2).2)) ∪ {(Sum.inr 0, Sum.inr 1)}

private def pV {m : Nat} (u : Fin m × Bool) : V m := Sum.inl (u.1, if u.2 then 6 else 4)

private def coverV {m : Nat} (C : Finset (V m)) : Prop := ∀ e ∈ EV m, e.1 ∈ C ∨ e.2 ∈ C

private lemma coverV_iff {m : Nat} (C : Finset (V m)) :
    coverV C ↔ (∀ (i : Fin m) (j : Fin 20), loc i (T j).1 ∈ C ∨ loc i (T j).2 ∈ C) ∧
      (Sum.inr 0 ∈ C ∨ Sum.inr 1 ∈ C) := by
  unfold coverV EV
  constructor
  · intro h
    refine ⟨fun i j => ?_, ?_⟩
    · exact h _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩))
    · exact h _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
  · rintro ⟨h1, h2⟩ e he
    rcases Finset.mem_union.1 he with he | he
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 he
      exact h1 x.1 x.2
    · rw [Finset.mem_singleton.1 he]
      exact h2

private lemma EV_ne {m : Nat} : ∀ e ∈ EV m, e.1 ≠ e.2 := by
  intro e he
  unfold EV at he
  rcases Finset.mem_union.1 he with he | he
  · obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 he
    exact fun h => T_ne x.2 (loc_inj x.1 h)
  · rw [Finset.mem_singleton.1 he]
    simp

private lemma EV_card {m : Nat} : (EV m).card ≤ 20 * m + 3 := by
  unfold EV
  have h1 := Finset.card_union_le ((Finset.univ : Finset (Fin m × Fin 20)).image
    (fun x => (loc x.1 (T x.2).1, loc x.1 (T x.2).2))) {((Sum.inr 0 : V m), (Sum.inr 1 : V m))}
  have h2 := Finset.card_image_le (s := (Finset.univ : Finset (Fin m × Fin 20)))
    (f := fun x => ((loc x.1 (T x.2).1 : V m), (loc x.1 (T x.2).2 : V m)))
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h2
  rw [Finset.card_singleton] at h1
  omega

private lemma pV_inj {m : Nat} : Function.Injective (pV (m := m)) := by
  rintro ⟨i, b⟩ ⟨i', b'⟩ h
  have h1 := Prod.ext_iff.1 (Sum.inl.inj h)
  obtain ⟨h3, h4⟩ := h1
  simp only at h3 h4
  subst h3
  cases b <;> cases b' <;> simp_all

private lemma card_split {m : Nat} (C : Finset (V m)) :
    C.card = ∑ i : Fin m, ∑ r : Fin 8, (if (Sum.inl (i, r) : V m) ∈ C then 1 else 0)
      + ∑ g : Fin 3, (if (Sum.inr g : V m) ∈ C then 1 else 0) := by
  have h : C.card = ∑ v : V m, if v ∈ C then 1 else 0 := by
    rw [← Finset.card_filter]
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [h, Fintype.sum_sum_type, Fintype.sum_prod_type]

private lemma toNat_dec (P : Prop) [Decidable P] : (decide P).toNat = if P then 1 else 0 := by
  by_cases h : P <;> simp [h]

private lemma cntI_eq {m : Nat} (C : Finset (V m)) (i : Fin m) :
    ∑ r : Fin 8, (if (Sum.inl (i, r) : V m) ∈ C then 1 else 0)
      = cnt8 (fun r => decide (loc i r ∈ C)) := by
  unfold cnt8
  apply Finset.sum_congr rfl
  intro r _
  rw [toNat_dec, loc_cast]

private lemma cover_lb {m : Nat} (C : Finset (V m)) (hC : coverV C) :
    (∀ i : Fin m, 5 ≤ ∑ r : Fin 8, (if (Sum.inl (i, r) : V m) ∈ C then 1 else 0)) ∧
      1 ≤ ∑ g : Fin 3, (if (Sum.inr g : V m) ∈ C then 1 else 0) ∧ 5 * m + 1 ≤ C.card := by
  obtain ⟨h1, h2⟩ := (coverV_iff C).1 hC
  have ha : ∀ i : Fin m, 5 ≤ ∑ r : Fin 8, (if (Sum.inl (i, r) : V m) ∈ C then 1 else 0) := by
    intro i
    rw [cntI_eq]
    refine (gadS _ (fun j => ?_)).1
    rcases h1 i j with h | h
    · exact Or.inl (decide_eq_true h)
    · exact Or.inr (decide_eq_true h)
  have hb : 1 ≤ ∑ g : Fin 3, (if (Sum.inr g : V m) ∈ C then 1 else 0) := by
    rw [Fin.sum_univ_three]
    rcases h2 with h | h
    · rw [if_pos h]
      omega
    · rw [if_pos h]
      omega
  refine ⟨ha, hb, ?_⟩
  rw [card_split C]
  have hs : ∑ _i : Fin m, 5 ≤ ∑ i : Fin m, ∑ r : Fin 8,
      (if (Sum.inl (i, r) : V m) ∈ C then 1 else 0) := Finset.sum_le_sum (fun i _ => ha i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hs
  omega

private def inC {m : Nat} (x : Finset (Fin m)) (σ : Bool) : V m → Bool
  | Sum.inl (i, r) => memS (decide (i ∈ x)) σ (Fin.castLE (by decide) r)
  | Sum.inr g => if g = 0 then !σ else if g = 1 then σ else false

private lemma inC_loc {m : Nat} (x : Finset (Fin m)) (σ : Bool) (i : Fin m) (r : Fin 10) :
    inC x σ (loc i r) = memS (decide (i ∈ x)) σ r := by
  have h8 := (gadC (decide (i ∈ x)) σ).2.2.2.2.1
  have h9 := (gadC (decide (i ∈ x)) σ).2.2.2.2.2
  fin_cases r
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact h8.symm
  · exact h9.symm

private lemma exists_cover {m : Nat} (x : Finset (Fin m)) (σ : Bool) :
    ∃ C : Finset (V m), coverV C ∧ C.card = 5 * m + 1 ∧
      (∀ i, pV (i, false) ∈ C ↔ i ∈ x) ∧
      (∀ i, pV (i, true) ∈ C ↔ (xor (decide (i ∈ x)) σ = true)) := by
  obtain ⟨C, hCdef⟩ : ∃ C : Finset (V m), C = Finset.univ.filter (fun v => inC x σ v = true) :=
    ⟨_, rfl⟩
  have hmem : ∀ v, v ∈ C ↔ inC x σ v = true := by
    intro v
    rw [hCdef]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · rw [coverV_iff]
    refine ⟨fun i j => ?_, ?_⟩
    · rw [hmem, hmem, inC_loc, inC_loc]
      exact (gadC (decide (i ∈ x)) σ).1 j
    · rw [hmem, hmem]
      cases σ
      · left; rfl
      · right; rfl
  · rw [card_split C]
    have h1 : ∀ i : Fin m, ∑ r : Fin 8, (if (Sum.inl (i, r) : V m) ∈ C then 1 else 0) = 5 := by
      intro i
      rw [cntI_eq]
      have h2 : (fun r => decide (loc i r ∈ C)) = memS (decide (i ∈ x)) σ := by
        funext r
        rw [← inC_loc x σ i r]
        by_cases h : loc i r ∈ C
        · rw [decide_eq_true h, (hmem _).1 h]
        · rw [decide_eq_false h]
          cases hh : inC x σ (loc i r)
          · rfl
          · exact absurd ((hmem _).2 hh) h
      rw [h2]
      exact (gadC (decide (i ∈ x)) σ).2.1
    have h3 : ∑ g : Fin 3, (if (Sum.inr g : V m) ∈ C then 1 else 0) = 1 := by
      rw [Fin.sum_univ_three]
      simp only [hmem]
      cases σ <;> rfl
    rw [Finset.sum_congr rfl (fun i _ => h1 i), h3, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    omega
  · intro i
    rw [hmem]
    have h4 := (gadC (decide (i ∈ x)) σ).2.2.1
    show memS (decide (i ∈ x)) σ 4 = true ↔ i ∈ x
    rw [h4]
    exact decide_eq_true_iff
  · intro i
    rw [hmem]
    have h6 := (gadC (decide (i ∈ x)) σ).2.2.2.1
    show memS (decide (i ∈ x)) σ 6 = true ↔ _
    rw [h6]

private lemma opt_struct {m : Nat} (C : Finset (V m)) (hC : coverV C)
    (hopt : ∀ D : Finset (V m), coverV D → C.card ≤ D.card) :
    (∀ i : Fin m, pV (i, true) ∈ C ↔ pV (i, false) ∈ C) ∨
      (∀ i : Fin m, pV (i, true) ∈ C ↔ pV (i, false) ∉ C) := by
  obtain ⟨D, hD, hDc, -, -⟩ := exists_cover (∅ : Finset (Fin m)) false
  have hle := hopt D hD
  obtain ⟨ha, hb, hlb⟩ := cover_lb C hC
  have hcs := card_split C
  have hs : ∑ _i : Fin m, 5 ≤ ∑ i : Fin m, ∑ r : Fin 8,
      (if (Sum.inl (i, r) : V m) ∈ C then 1 else 0) := Finset.sum_le_sum (fun i _ => ha i)
  have hs' := hs
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hs'
  have hg1 : ∑ g : Fin 3, (if (Sum.inr g : V m) ∈ C then 1 else 0) = 1 := by omega
  have hsum : ∑ _i : Fin m, 5 = ∑ i : Fin m, ∑ r : Fin 8,
      (if (Sum.inl (i, r) : V m) ∈ C then 1 else 0) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  have h5 : ∀ i : Fin m, ∑ r : Fin 8, (if (Sum.inl (i, r) : V m) ∈ C then 1 else 0) = 5 := by
    intro i
    exact ((Finset.sum_eq_sum_iff_of_le (fun i _ => ha i)).1 hsum i (Finset.mem_univ i)).symm
  obtain ⟨h1, h2⟩ := (coverV_iff C).1 hC
  have hgad : ∀ i : Fin m, ((Sum.inr 1 : V m) ∉ C → (pV (i, false) ∈ C ↔ pV (i, true) ∈ C)) ∧
      ((Sum.inr 0 : V m) ∉ C → (pV (i, false) ∈ C ↔ pV (i, true) ∉ C)) := by
    intro i
    have h := h5 i
    rw [cntI_eq] at h
    have hg := (gadS (fun r => decide (loc i r ∈ C)) (fun j => by
      rcases h1 i j with h | h
      · exact Or.inl (decide_eq_true h)
      · exact Or.inr (decide_eq_true h))).2 h
    constructor
    · intro hn
      have h3 : decide (loc i 4 ∈ C) = decide (loc i 6 ∈ C) := hg.1 (decide_eq_false hn)
      exact decide_eq_decide.1 h3
    · intro hn
      have h3 : decide (loc i 4 ∈ C) = !decide (loc i 6 ∈ C) := hg.2 (decide_eq_false hn)
      show loc i 4 ∈ C ↔ ¬ loc i 6 ∈ C
      by_cases h6 : loc i 6 ∈ C
      · rw [decide_eq_true h6] at h3
        have := of_decide_eq_false h3
        exact ⟨fun h => absurd h this, fun h => absurd h6 h⟩
      · rw [decide_eq_false h6] at h3
        have := of_decide_eq_true h3
        exact ⟨fun _ => h6, fun _ => this⟩
  rw [Fin.sum_univ_three] at hg1
  by_cases hg : (Sum.inr 1 : V m) ∈ C
  · right
    have h0 : (Sum.inr 0 : V m) ∉ C := by
      intro h0
      rw [if_pos hg, if_pos h0] at hg1
      omega
    intro i
    have := (hgad i).2 h0
    tauto
  · left
    intro i
    exact ((hgad i).1 hg).symm

private theorem hostV (m : Nat) :
    (∀ e ∈ EV m, e.1 ≠ e.2) ∧ Function.Injective (pV (m := m)) ∧ (EV m).card ≤ 20 * m + 3 ∧
    (∀ C : Finset (V m), (coverV C ∧ ∀ D : Finset (V m), coverV D → C.card ≤ D.card) →
      (∀ i : Fin m, pV (i, true) ∈ C ↔ pV (i, false) ∈ C) ∨
      (∀ i : Fin m, pV (i, true) ∈ C ↔ pV (i, false) ∉ C)) ∧
    (∀ x : Finset (Fin m), ∃ C : Finset (V m),
      (coverV C ∧ ∀ D : Finset (V m), coverV D → C.card ≤ D.card) ∧
      (∀ i, pV (i, false) ∈ C ↔ i ∈ x) ∧ (∀ i, pV (i, true) ∈ C ↔ i ∈ x)) ∧
    (∀ x : Finset (Fin m), ∃ C : Finset (V m),
      (coverV C ∧ ∀ D : Finset (V m), coverV D → C.card ≤ D.card) ∧
      (∀ i, pV (i, false) ∈ C ↔ i ∈ x) ∧ (∀ i, pV (i, true) ∈ C ↔ i ∉ x)) := by
  refine ⟨EV_ne, pV_inj, EV_card, fun C hC => opt_struct C hC.1 hC.2, ?_, ?_⟩
  · intro x
    obtain ⟨C, hC, hCc, hf, ht⟩ := exists_cover x false
    refine ⟨C, ⟨hC, fun D hD => ?_⟩, hf, fun i => ?_⟩
    · have := (cover_lb D hD).2.2
      omega
    · rw [ht i, Bool.xor_false]
      exact decide_eq_true_iff
  · intro x
    obtain ⟨C, hC, hCc, hf, ht⟩ := exists_cover x true
    refine ⟨C, ⟨hC, fun D hD => ?_⟩, hf, fun i => ?_⟩
    · have := (cover_lb D hD).2.2
      omega
    · rw [ht i, Bool.xor_true]
      by_cases h : i ∈ x <;> simp [h]

private theorem mem_filter_g {α : Type*} {p : α → Prop} {d : DecidablePred p} {s : Finset α} {a : α} :
    a ∈ s.filter p ↔ a ∈ s ∧ p a := Finset.mem_filter

private theorem univ_sdiff_g {α : Type*} [Fintype α] {d : DecidableEq α} (e f : Finset α)
    (hf : ∀ j, j ∈ f ↔ j ∉ e) : Finset.univ \ e = f := by
  ext j
  rw [Finset.mem_sdiff, hf]
  simp only [Finset.mem_univ, true_and]

private theorem sel_mem_g {X : Type} [Fintype X] {β : Type} {dβ : DecidableEq β} {P : X → Prop}
    {dP : DecidablePred P} (f : X → β) (q : β) :
    q ∈ (Finset.univ.filter P).image f ↔ ∃ C, P C ∧ f C = q := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨C, hC, rfl⟩
    exact ⟨C, (Finset.mem_filter.1 hC).2, rfl⟩
  · rintro ⟨C, hC, rfl⟩
    exact ⟨C, Finset.mem_filter.2 ⟨Finset.mem_univ _, hC⟩, rfl⟩

private noncomputable def vwC {n m : Nat} (p : Fin m × Bool → Fin n) (C : Finset (Fin n)) (b : Bool) :
    Finset (Fin m) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Finset.univ.filter (fun i : Fin m => p (i,b) ∈ C)

private lemma mem_vwC {n m : Nat} (p : Fin m × Bool → Fin n) (C : Finset (Fin n)) (b : Bool) (i : Fin m) :
    i ∈ vwC p C b ↔ p (i,b) ∈ C := by
  unfold vwC
  rw [mem_filter_g]
  simp only [Finset.mem_univ, true_and]

private noncomputable def encC {m k : Nat} (name : (Fin k × Bool) ↪ Fin m) (K : Bool → Finset (Fin m))
    (b : Bool) (S : Finset (Fin k × Bool)) : Finset (Finset (Fin m)) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (((S.image name) ∪ K b).powersetCard 2).filter (fun e =>
    ∀ i : Fin k, ¬ (name (i,false) ∈ e ∧ name (i,true) ∈ e))

private lemma mem_encC {m k : Nat} (name : (Fin k × Bool) ↪ Fin m) (K : Bool → Finset (Fin m))
    (b : Bool) (S : Finset (Fin k × Bool)) (e : Finset (Fin m)) (he : e.card = 2) :
    e ∈ encC name K b S ↔ encP name K b S e := by
  unfold encC encP
  rw [mem_filter_g, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨h1, _⟩, h2⟩
    refine ⟨fun j hj => ?_, h2⟩
    have := h1 hj
    rw [mem_union_g, mem_image_g] at this
    exact this
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun j hj => ?_, he⟩, h2⟩
    rw [mem_union_g, mem_image_g]
    exact h1 j hj

private theorem host : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ (m : Nat), 0 < m →
  let n := 8*m+3
  ∃ (G : Finset (Fin n × Fin n)) (w : Fin n → Nat) (p : Fin m × Bool → Fin n),
    let cover := fun (C : Finset (Fin n)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
    let view := fun (C : Finset (Fin n)) (b : Bool) =>
      Finset.univ.filter (fun i : Fin m => p (i,b) ∈ C)
    let old := fun (C : Finset (Fin n)) => C.sum (fun v => w v)
    let opt := fun (cost : Finset (Fin n) → ℤ) (C : Finset (Fin n)) =>
      cover C ∧ ∀ D, cover D → cost C ≤ cost D
    let oldZ := fun (C : Finset (Fin n)) => (old C : ℤ)
    (∀ e ∈ G, e.1 < e.2) ∧ Function.Injective p ∧ (∀ u, w (p u) = 1) ∧
    (∀ v, w v = 1 ∨ w v = 2) ∧ G.card ≤ 20*m+3 ∧
    (∀ C, opt oldZ C → view C true = view C false ∨ view C true = Finset.univ \ view C false) ∧
    (∀ x : Finset (Fin m), ∀ y ∈ ({x, Finset.univ \ x} : Finset (Finset (Fin m))),
      ∃ C, opt oldZ C ∧ view C false = x ∧ view C true = y)) := by
  intro m _
  dsimp only
  obtain ⟨hne, hinj, hcard, h4, h5a, h5b⟩ := hostV m
  have hcardV : Fintype.card (V m) = 8*m+3 := by
    simp [Fintype.card_sum, Fintype.card_prod]
    omega
  obtain ⟨e⟩ : Nonempty (V m ≃ Fin (8*m+3)) := ⟨Fintype.equivFinOfCardEq hcardV⟩
  obtain ⟨G, hGdef⟩ : ∃ G : Finset (Fin (8*m+3) × Fin (8*m+3)), G = (EV m).image
      (fun ed => if e ed.1 < e ed.2 then (e ed.1, e ed.2) else (e ed.2, e ed.1)) := ⟨_, rfl⟩
  have hφ : ∀ (C : Finset (Fin (8*m+3))) (v : V m),
      v ∈ C.map e.symm.toEmbedding ↔ e v ∈ C := by
    intro C v
    rw [Finset.mem_map_equiv, Equiv.symm_symm]
  have hψ : ∀ (D : Finset (V m)) (u : Fin (8*m+3)),
      u ∈ D.map e.toEmbedding ↔ e.symm u ∈ D := fun D u => Finset.mem_map_equiv
  have hφψ : ∀ D : Finset (V m), (D.map e.toEmbedding).map e.symm.toEmbedding = D := by
    intro D
    ext v
    rw [hφ, hψ, Equiv.symm_apply_apply]
  have hG1 : ∀ g ∈ G, g.1 < g.2 := by
    intro g hg
    rw [hGdef] at hg
    obtain ⟨ed, hed, rfl⟩ := Finset.mem_image.1 hg
    by_cases hlt : e ed.1 < e ed.2
    · rw [if_pos hlt]
      exact hlt
    · rw [if_neg hlt]
      exact lt_of_le_of_ne (not_lt.1 hlt) (fun h => hne ed hed (e.injective h.symm))
  have hcovG : ∀ C : Finset (Fin (8*m+3)),
      (∀ g ∈ G, g.1 ∈ C ∨ g.2 ∈ C) ↔ coverV (C.map e.symm.toEmbedding) := by
    intro C
    constructor
    · intro h ed hed
      have h1 := h _ (by rw [hGdef]; exact Finset.mem_image.2 ⟨ed, hed, rfl⟩)
      rw [hφ, hφ]
      by_cases hlt : e ed.1 < e ed.2
      · rw [if_pos hlt] at h1
        exact h1
      · rw [if_neg hlt] at h1
        exact h1.symm
    · intro h g hg
      rw [hGdef] at hg
      obtain ⟨ed, hed, rfl⟩ := Finset.mem_image.1 hg
      have h1 := h ed hed
      rw [hφ, hφ] at h1
      by_cases hlt : e ed.1 < e ed.2
      · rw [if_pos hlt]
        exact h1
      · rw [if_neg hlt]
        exact h1.symm
  have hsum1 : ∀ C : Finset (Fin (8*m+3)), (C.sum (fun _ => 1) : ℕ) = C.card :=
    fun C => (Finset.card_eq_sum_ones C).symm
  have hopt : ∀ C : Finset (Fin (8*m+3)),
      ((∀ g ∈ G, g.1 ∈ C ∨ g.2 ∈ C) ∧ ∀ D : Finset (Fin (8*m+3)), (∀ g ∈ G, g.1 ∈ D ∨ g.2 ∈ D) →
        ((C.sum (fun _ => 1) : ℕ) : ℤ) ≤ ((D.sum (fun _ => 1) : ℕ) : ℤ)) ↔
      (coverV (C.map e.symm.toEmbedding) ∧ ∀ D' : Finset (V m), coverV D' →
        (C.map e.symm.toEmbedding).card ≤ D'.card) := by
    intro C
    constructor
    · rintro ⟨hc, hmin⟩
      refine ⟨(hcovG C).1 hc, fun D' hD' => ?_⟩
      have h1 := hmin (D'.map e.toEmbedding) ((hcovG _).2 (by rw [hφψ]; exact hD'))
      rw [hsum1, hsum1, Finset.card_map] at h1
      rw [Finset.card_map]
      exact_mod_cast h1
    · rintro ⟨hc, hmin⟩
      refine ⟨(hcovG C).2 hc, fun D hD => ?_⟩
      have h1 := hmin _ ((hcovG D).1 hD)
      rw [Finset.card_map, Finset.card_map] at h1
      rw [hsum1, hsum1]
      exact_mod_cast h1
  refine ⟨G, fun _ => 1, fun u => e (pV u), ?_⟩
  dsimp only
  refine ⟨hG1, fun a b h => hinj (e.injective h), fun _ => rfl, fun _ => Or.inl rfl, ?_, ?_, ?_⟩
  · rw [hGdef]
    exact le_trans Finset.card_image_le hcard
  · intro C hC
    have hV := (hopt C).1 hC
    rcases h4 _ hV with h | h
    · left
      ext i
      rw [mem_filter_g, mem_filter_g]
      simp only [Finset.mem_univ, true_and]
      have h1 := h i
      rw [hφ, hφ] at h1
      exact h1
    · right
      ext i
      rw [mem_sdiff_g, mem_filter_g, mem_filter_g]
      simp only [Finset.mem_univ, true_and]
      have h1 := h i
      rw [hφ, hφ] at h1
      exact h1
  · intro x y hy
    rw [mem_pair_g] at hy
    rcases hy with hy | hy
    · rw [hy]
      obtain ⟨D, hD, hf, ht⟩ := h5a x
      refine ⟨D.map e.toEmbedding, (hopt _).2 (by rw [hφψ]; exact hD), ?_, ?_⟩
      · ext i
        rw [mem_filter_g]
        simp only [Finset.mem_univ, true_and]
        rw [hψ, Equiv.symm_apply_apply]
        exact hf i
      · ext i
        rw [mem_filter_g]
        simp only [Finset.mem_univ, true_and]
        rw [hψ, Equiv.symm_apply_apply]
        exact ht i
    · rw [hy]
      obtain ⟨D, hD, hf, ht⟩ := h5b x
      refine ⟨D.map e.toEmbedding, (hopt _).2 (by rw [hφψ]; exact hD), ?_, ?_⟩
      · ext i
        rw [mem_filter_g]
        simp only [Finset.mem_univ, true_and]
        rw [hψ, Equiv.symm_apply_apply]
        exact hf i
      · ext i
        rw [mem_filter_g, mem_sdiff_g]
        simp only [Finset.mem_univ, true_and]
        rw [hψ, Equiv.symm_apply_apply]
        exact ht i

private theorem names : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∀ (k d m : Nat), m = 2*k+2*d →
      ∃ (name : (Fin k × Bool) ↪ Fin m) (K : Bool → Finset (Fin m)),
        (∀ b, (K b).card = d ∧ Disjoint (K b) (Finset.univ.image name)) ∧
        Disjoint (K false) (K true)) := by
  intro k d m hm
  have hcard : Fintype.card ((Fin k × Bool) ⊕ (Bool × Fin d)) = m := by
    simp [Fintype.card_sum, Fintype.card_prod]
    omega
  obtain ⟨e⟩ : Nonempty (((Fin k × Bool) ⊕ (Bool × Fin d)) ≃ Fin m) :=
    ⟨Fintype.equivFinOfCardEq hcard⟩
  refine ⟨⟨fun u => e (Sum.inl u), fun a b h => Sum.inl.inj (e.injective h)⟩,
    fun b => Finset.univ.image (fun j : Fin d => e (Sum.inr (b, j))), ?_, ?_⟩
  · intro b
    refine ⟨?_, ?_⟩
    · rw [Finset.card_image_of_injective _
        (fun a c h => (Prod.ext_iff.1 (Sum.inr.inj (e.injective h))).2),
        Finset.card_univ, Fintype.card_fin]
    · rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨u, _, hu⟩ := mem_image_g.1 hx'
      exact Sum.inl_ne_inr (e.injective hu)
  · rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j', _, hj'⟩ := Finset.mem_image.1 hx'
    have h1 := (Prod.ext_iff.1 (Sum.inr.inj (e.injective hj'))).1
    exact Bool.false_ne_true h1.symm

private theorem partB : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ (m n : Nat) (G : Finset (Fin n × Fin n)) (w : Fin n → Nat) (p : Fin m × Bool → Fin n),
    let cover := fun (C : Finset (Fin n)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
    let view := fun (C : Finset (Fin n)) (b : Bool) =>
      Finset.univ.filter (fun i : Fin m => p (i,b) ∈ C)
    let old := fun (C : Finset (Fin n)) => C.sum (fun v => w v)
    let opt := fun (cost : Finset (Fin n) → ℤ) (C : Finset (Fin n)) =>
      cover C ∧ ∀ D, cover D → cost C ≤ cost D
    let oldZ := fun (C : Finset (Fin n)) => (old C : ℤ)
    let newCost := fun (B : Nat) (d : Fin m × Bool → ℤ) (C : Finset (Fin n)) =>
      (B : ℤ)*oldZ C + (view C false).sum (fun i => d (i,false)) +
        (view C true).sum (fun i => d (i,true))
    let within := fun (B H s : Nat) (d : Fin m × Bool → ℤ) =>
      0 < B ∧ (∀ u, (d u).natAbs ≤ H ∧ 0 ≤ (B : ℤ)*(w (p u) : ℤ) + d u) ∧
        (Finset.univ.filter (fun u => d u ≠ 0)).card ≤ s
    (∀ u, w (p u) = 1) →
    (∀ C, opt oldZ C → view C true = view C false ∨ view C true = Finset.univ \ view C false) →
    (∀ x : Finset (Fin m), ∀ y ∈ ({x, Finset.univ \ x} : Finset (Finset (Fin m))),
      ∃ C, opt oldZ C ∧ view C false = x ∧ view C true = y) →
    let query := fun (A D : Finset (Finset (Fin m))) (lo hi B s : Nat) =>
      (∃ d, within B 1 s d ∧
        (∀ C, opt (newCost B d) C → opt oldZ C) ∧
        let selected := (Finset.univ.filter (fun C : Finset (Fin n) => opt (newCost B d) C)).image
          (fun C => (view C false,view C true))
        (∅,∅) ∈ selected ∧ (∅,Finset.univ) ∈ selected ∧
        2*2^lo ≤ selected.card ∧ selected.card ≤ 2*2^hi ∧
        ∀ e : Finset (Fin m), e.card = 2 →
          ((e,e) ∈ selected → e ∈ A) ∧ ((e,Finset.univ \ e) ∈ selected → e ∈ D))
    ∀ k d : Nat, 2 ≤ k → 0 < d → m = 2*k+2*d →
      ∀ (name : (Fin k × Bool) ↪ Fin m) (K : Bool → Finset (Fin m)),
        (∀ b, (K b).card = d ∧ Disjoint (K b) (Finset.univ.image name)) →
        Disjoint (K false) (K true) →
        let enc := fun (b : Bool) (S : Finset (Fin k × Bool)) =>
          (((S.image name) ∪ K b).powersetCard 2).filter (fun e =>
            ∀ i : Fin k, ¬ (name (i,false) ∈ e ∧ name (i,true) ∈ e))
        ∀ S T : Finset (Fin k × Bool), query (enc false S) (enc true T)
          (k+d) (k+d) (d+1) (m-(k+d)+3*d) ↔
            ∃ word : Fin k → Bool, (∀ i, (i,word i) ∈ S) ∧ (∀ i, (i,word i) ∈ T)) := by
  intro m n G w p
  dsimp only
  intro hw H1 H2 k d hk _ hm name K hK hKK S T
  have H1' : ∀ C : Finset (Fin n),
      optO (fun C : Finset (Fin n) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C)
        (fun C : Finset (Fin n) => C.sum (fun v => w v)) C →
      vwC p C true = vwC p C false ∨ vwC p C true = (vwC p C false)ᶜ := by
    intro C hC
    rcases H1 C hC with h | h
    · left
      exact h
    · right
      ext i
      have hi := Finset.ext_iff.1 h i
      rw [mem_sdiff_g] at hi
      rw [Finset.mem_compl]
      exact hi.trans ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  have H2s' : ∀ x : Finset (Fin m), ∃ C : Finset (Fin n),
      optO (fun C : Finset (Fin n) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C)
        (fun C : Finset (Fin n) => C.sum (fun v => w v)) C ∧
      vwC p C false = x ∧ vwC p C true = x := by
    intro x
    obtain ⟨C, hC, hf, ht⟩ := H2 x x (mem_pair_g.2 (Or.inl rfl))
    exact ⟨C, hC, hf, ht⟩
  have H2c' : ∀ x : Finset (Fin m), ∃ C : Finset (Fin n),
      optO (fun C : Finset (Fin n) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C)
        (fun C : Finset (Fin n) => C.sum (fun v => w v)) C ∧
      vwC p C false = x ∧ vwC p C true = xᶜ := by
    intro x
    obtain ⟨C, hC, hf, ht⟩ := H2 x _ (mem_pair_g.2 (Or.inr rfl))
    refine ⟨C, hC, hf, ?_⟩
    ext i
    have hi := Finset.ext_iff.1 ht i
    rw [mem_sdiff_g] at hi
    rw [Finset.mem_compl]
    exact hi.trans ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  have hKc : ∀ b, (K b).card = d := fun b => (hK b).1
  have hKn : ∀ b u, name u ∉ K b := by
    intro b u hu
    exact Finset.disjoint_left.1 (hK b).2 hu (mem_image_g.2 ⟨u, Finset.mem_univ _, rfl⟩)
  have hKK' : ∀ j, j ∈ K false → j ∉ K true := fun j hj => Finset.disjoint_left.1 hKK hj
  constructor
  · rintro ⟨dd, ⟨_, _, hcnt⟩, hnew, h1, h2, h3, _, h5⟩
    have hN : ∃ N : Finset (Fin m × Bool), (∀ u, dd u ≠ 0 → u ∈ N) ∧
        N.card ≤ m - (k+d) + 3*d := by
      refine ⟨_, ?_, hcnt⟩
      intro u hu
      exact mem_filter_g.2 ⟨Finset.mem_univ _, hu⟩
    refine dirFwd hm hk (fun C : Finset (Fin n) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C)
      (fun C : Finset (Fin n) => C.sum (fun v => w v)) (fun C => vwC p C false)
      (fun C => vwC p C true) H1' H2s' H2c' name K hKc hKn hKK' S T dd hN hnew _
      (fun q => sel_mem_g _ q) h1 h2 h3 ?_
    intro e he
    obtain ⟨a, b⟩ := h5 e he
    refine ⟨fun h => (mem_encC name K false S e he).1 (a h),
      fun h => (mem_encC name K true T e he).1 (b ?_)⟩
    rw [univ_sdiff_g e eᶜ (fun j => Finset.mem_compl)]
    exact h
  · rintro ⟨word, hS, hT⟩
    obtain ⟨dd, hnat, hcnt, hnew, hsel⟩ := dirBack hm hk
      (fun C : Finset (Fin n) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C)
      (fun C : Finset (Fin n) => C.sum (fun v => w v)) (fun C => vwC p C false)
      (fun C => vwC p C true) H1' H2s' H2c' name K hKc hKn hKK' S T word hS hT
    refine ⟨dd, ⟨Nat.succ_pos d, fun u => ⟨hnat u, ?_⟩,
      hcnt _ (fun u hu => (mem_filter_g.1 hu).2)⟩, hnew, ?_⟩
    · rw [hw u]
      have := hnat u
      push_cast
      omega
    · refine ⟨(hsel _ (fun q => sel_mem_g _ q)).1, (hsel _ (fun q => sel_mem_g _ q)).2.1,
        (hsel _ (fun q => sel_mem_g _ q)).2.2.1, (hsel _ (fun q => sel_mem_g _ q)).2.2.2.1, ?_⟩
      intro e he
      refine ⟨fun h => (mem_encC name K false S e he).2
          (((hsel _ (fun q => sel_mem_g _ q)).2.2.2.2 e he).1 h), fun h => ?_⟩
      rw [univ_sdiff_g e eᶜ (fun j => Finset.mem_compl)] at h
      exact (mem_encC name K true T e he).2
          (((hsel _ (fun q => sel_mem_g _ q)).2.2.2.2 e he).2 h)

end PEqualNP.Outside.L_lib_2018

theorem PEqualNP.Outside.L_lib_2018 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (m : Nat), 0 < m →
  let n := 8*m+3
  ∃ (G : Finset (Fin n × Fin n)) (w : Fin n → Nat) (p : Fin m × Bool → Fin n),
    let cover := fun (C : Finset (Fin n)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
    let view := fun (C : Finset (Fin n)) (b : Bool) =>
      Finset.univ.filter (fun i : Fin m => p (i,b) ∈ C)
    let old := fun (C : Finset (Fin n)) => C.sum (fun v => w v)
    let opt := fun (cost : Finset (Fin n) → ℤ) (C : Finset (Fin n)) =>
      cover C ∧ ∀ D, cover D → cost C ≤ cost D
    let oldZ := fun (C : Finset (Fin n)) => (old C : ℤ)
    let newCost := fun (B : Nat) (d : Fin m × Bool → ℤ) (C : Finset (Fin n)) =>
      (B : ℤ)*oldZ C + (view C false).sum (fun i => d (i,false)) +
        (view C true).sum (fun i => d (i,true))
    let within := fun (B H s : Nat) (d : Fin m × Bool → ℤ) =>
      0 < B ∧ (∀ u, (d u).natAbs ≤ H ∧ 0 ≤ (B : ℤ)*(w (p u) : ℤ) + d u) ∧
        (Finset.univ.filter (fun u => d u ≠ 0)).card ≤ s
    (∀ e ∈ G, e.1 < e.2) ∧ Function.Injective p ∧ (∀ u, w (p u) = 1) ∧
    (∀ v, w v = 1 ∨ w v = 2) ∧ G.card ≤ 20*m+3 ∧
    (∀ C, opt oldZ C → view C true = view C false ∨ view C true = Finset.univ \ view C false) ∧
    (∀ x : Finset (Fin m), ∀ y ∈ ({x, Finset.univ \ x} : Finset (Finset (Fin m))),
      ∃ C, opt oldZ C ∧ view C false = x ∧ view C true = y) ∧
    let query := fun (A D : Finset (Finset (Fin m))) (lo hi B s : Nat) =>
      (∃ d, within B 1 s d ∧
        (∀ C, opt (newCost B d) C → opt oldZ C) ∧
        let selected := (Finset.univ.filter (fun C : Finset (Fin n) => opt (newCost B d) C)).image
          (fun C => (view C false,view C true))
        (∅,∅) ∈ selected ∧ (∅,Finset.univ) ∈ selected ∧
        2*2^lo ≤ selected.card ∧ selected.card ≤ 2*2^hi ∧
        ∀ e : Finset (Fin m), e.card = 2 →
          ((e,e) ∈ selected → e ∈ A) ∧ ((e,Finset.univ \ e) ∈ selected → e ∈ D))
    ∀ k d : Nat, 2 ≤ k → 0 < d → m = 2*k+2*d →
      let Word := Fin k → Bool
      let Mask := Finset (Fin k × Bool)
      let W := Finset (Fin m)
      let inside := fun (word : Word) (S : Mask) => ∀ i, (i,word i) ∈ S
      ∃ (name : (Fin k × Bool) ↪ Fin m) (K : Bool → W),
        (∀ b, (K b).card = d ∧ Disjoint (K b) (Finset.univ.image name)) ∧
        Disjoint (K false) (K true) ∧
        let enc := fun (b : Bool) (S : Mask) =>
          (((S.image name) ∪ K b).powersetCard 2).filter (fun e =>
            ∀ i : Fin k, ¬ (name (i,false) ∈ e ∧ name (i,true) ∈ e))
        let accept := fun (S T : Mask) => query (enc false S) (enc true T)
          (k+d) (k+d) (d+1) (m-(k+d)+3*d)
        let fits := fun (s loss gain : Nat) => ∃ P : Finset Mask, P.card ≤ s ∧
          ∃ read : Finset Mask → Mask → Prop, ∀ S : Mask,
            let truth := P.filter (fun test => accept S test)
            ∀ Y : Finset Mask, Y ⊆ P → (truth \ Y).card ≤ loss → (Y \ truth).card ≤ gain →
              ∀ T : Mask, read Y T ↔ accept S T
        (∀ S T, accept S T ↔ ∃ word, inside word S ∧ inside word T) ∧
        ∀ loss gain : Nat,
          let t := loss+gain+1
          ((∃ s, fits s loss gain) ↔ t ≤ 2^(k-1)) ∧
          (t ≤ k → ∀ s, fits s loss gain ↔ 2*k*t ≤ s) ∧
          ∀ h z : Nat, 2 ≤ h → h ≤ k → z ≤ Nat.choose (k-1) (h-1) →
            t = (Finset.range (h-1)).sum (fun a => Nat.choose (k-1) a) + z →
            let n := (Finset.range h).sum (fun a =>
              if a = 0 then 0 else 2^a * Nat.choose k a)
            (∀ s, fits s loss gain → h*n + 2^h*k*z ≤ h*s) ∧
            fits (n + 2^h*((k*z+h-1)/h)) loss gain ∧
            (h ∣ k*z → ∀ s, fits s loss gain ↔ n + 2^h*(k*z/h) ≤ s)) := by
  intro m hm
  obtain ⟨G, w, p, hhost⟩ := PEqualNP.Outside.L_lib_2018.host m hm
  intro n
  refine ⟨G, w, p, ?_⟩
  intro cover view old opt oldZ newCost within
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hhost
  refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_⟩
  intro query k d hk hd hmk Word Mask W inside
  obtain ⟨name, K, hK, hKK⟩ := PEqualNP.Outside.L_lib_2018.names k d m hmk
  refine ⟨name, K, hK, hKK, ?_⟩
  intro enc accept fits
  have hacc : ∀ S T, accept S T ↔
      ∃ word : Fin k → Bool, (∀ i, (i,word i) ∈ S) ∧ (∀ i, (i,word i) ∈ T) :=
    PEqualNP.Outside.L_lib_2018.partB m (8*m+3) G w p h3 h6 h7 k d hk hd hmk name K hK hKK
  exact ⟨hacc, PEqualNP.Outside.L_lib_2018.comb k hk accept hacc⟩

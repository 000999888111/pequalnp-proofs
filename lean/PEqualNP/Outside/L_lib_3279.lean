import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3279

open Finset

lemma ite_iff' {P Q : Prop} {_ : Decidable P} {_ : Decidable Q} (h : P ↔ Q) (a b : ℝ) :
    ite P a b = ite Q a b := by
  by_cases hp : P
  · rw [if_pos hp, if_pos (h.1 hp)]
  · rw [if_neg hp, if_neg (fun hq => hp (h.2 hq))]

lemma sum_prod_mul {α β : Type} [Fintype α] [Fintype β] (f : α → ℝ) (g : β → ℝ) :
    ∑ s : α × β, f s.1 * g s.2 = (∑ a, f a) * ∑ b, g b := by
  rw [Fintype.sum_prod_type, Fintype.sum_mul_sum]

noncomputable def W {β : Type} [Fintype β] (p : ℝ) (σ : β → Bool) : ℝ :=
  ∏ i, if σ i = true then p else 1 - p

lemma marg {β : Type} [Fintype β] [DecidableEq β] (p : ℝ) (R : Finset β) (f : Finset β → ℝ) :
    ∑ a ∈ R.powerset, p^a.card * (1-p)^(R.card - a.card) * f a
      = ∑ σ : β → Bool, W p σ * f (R.filter (fun i => σ i = true)) := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := (univ : Finset (β → Bool))) (t := R.powerset)
    (g := fun σ : β → Bool => R.filter (fun i => σ i = true))
    (fun σ _ => mem_powerset.2 (filter_subset _ _))]
  refine sum_congr rfl (fun a ha => ?_)
  rw [mem_powerset] at ha
  have h1 : (univ.filter (fun σ : β → Bool => R.filter (fun i => σ i = true) = a))
      = Fintype.piFinset (fun i => if i ∈ R then {decide (i ∈ a)} else univ) := by
    ext σ
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h i
      split_ifs with hi
      · rw [mem_singleton, ← h]; simp [hi]
      · exact mem_univ _
    · intro h
      ext i
      rw [mem_filter]
      constructor
      · rintro ⟨hi, hs⟩
        have := h i
        rw [if_pos hi, mem_singleton, hs] at this
        exact of_decide_eq_true this.symm
      · intro hia
        have hi := ha hia
        have := h i
        rw [if_pos hi, mem_singleton] at this
        exact ⟨hi, by rw [this]; exact decide_eq_true hia⟩
  have h2 : ∑ σ ∈ univ.filter (fun σ : β → Bool => R.filter (fun i => σ i = true) = a),
        W p σ * f (R.filter (fun i => σ i = true))
      = (∑ σ ∈ univ.filter (fun σ : β → Bool => R.filter (fun i => σ i = true) = a), W p σ) * f a := by
    rw [sum_mul]; exact sum_congr rfl (fun σ hσ => by rw [(mem_filter.1 hσ).2])
  rw [h2, h1]
  congr 1
  unfold W
  rw [← Finset.prod_univ_sum (fun i => if i ∈ R then {decide (i ∈ a)} else univ)
    (fun _ c => if c = true then p else 1 - p)]
  have h3 : ∀ i, (∑ c ∈ (if i ∈ R then {decide (i ∈ a)} else univ : Finset Bool), (if c = true then p else 1-p))
      = if i ∈ R then (if i ∈ a then p else 1-p) else 1 := by
    intro i
    by_cases hi : i ∈ R
    · by_cases hia : i ∈ a <;> simp [hi, hia]
    · simp [hi]
  simp_rw [h3]
  rw [Fintype.prod_ite_mem, prod_ite, prod_const, prod_const, filter_mem_eq_inter,
    inter_eq_right.2 ha, ← sdiff_eq_filter, card_sdiff_of_subset ha]

lemma total {β : Type} [Fintype β] [DecidableEq β] (p : ℝ) : ∑ σ : β → Bool, W p σ = 1 := by
  unfold W
  rw [← Fintype.prod_sum (fun (_ : β) (c : Bool) => if c = true then p else 1-p)]
  simp

lemma allFalse {β : Type} [Fintype β] [DecidableEq β] (p : ℝ) (A : Finset β) :
    ∑ σ : β → Bool, W p σ * (if ∀ i ∈ A, σ i = false then 1 else 0) = (1-p)^A.card := by
  have h1 : ∀ σ : β → Bool, W p σ * (if ∀ i ∈ A, σ i = false then (1:ℝ) else 0)
      = ∏ i, ((if σ i = true then p else 1-p) * (if i ∈ A → σ i = false then (1:ℝ) else 0)) := by
    intro σ
    rw [prod_mul_distrib, prod_boole]
    unfold W
    congr 1
    exact ite_iff' (by simp) _ _
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun (i : β) (c : Bool) =>
    (if c = true then p else 1-p) * (if i ∈ A → c = false then (1:ℝ) else 0))]
  have h2 : ∀ i, ∑ c : Bool, ((if c = true then p else 1-p) * (if i ∈ A → c = false then (1:ℝ) else 0))
      = if i ∈ A then 1-p else 1 := by
    intro i
    by_cases hi : i ∈ A <;> simp [hi]
  simp_rw [h2]
  rw [Fintype.prod_ite_mem, prod_const]

abbrev Loc (q n : ℕ) := (Fin q → Bool) × (Fin n → Bool)

noncomputable def wl {q n : ℕ} (p : ℝ) (s : Loc q n) : ℝ := W p s.1 * W p s.2

section
variable {q n r : ℕ} (colors : Fin n → Fin q) (age : Fin n → Fin (r+1)) (p : ℝ)

def loc (t : ℕ) (x : Fin n) (s : Loc q n) : Finset (Fin q) :=
  (univ.erase (colors x)).filter (fun j => s.1 j = false ∧ ∀ y, (age y).val < t → colors y = j → s.2 y = false)

def H (x : Fin n) (s : Loc q n) : Prop :=
  ∀ t, t < r → t ≤ (age x).val → (loc colors age t x s = ∅ ↔ (age x).val = t)

noncomputable def bb (t : ℕ) (j : Fin q) : ℝ :=
  (1-p)^(1 + (univ.filter (fun y => (age y).val < t ∧ colors y = j)).card)

lemma wl_total : ∑ s : Loc q n, wl p s = 1 := by
  unfold wl
  rw [Fintype.sum_prod_type, ← sum_mul_sum, total, total, mul_one]

lemma wl_nonneg (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s : Loc q n) : 0 ≤ wl p s := by
  unfold wl W
  refine mul_nonneg (prod_nonneg fun i _ => ?_) (prod_nonneg fun i _ => ?_) <;>
    split_ifs <;> linarith

lemma mono {t t' : ℕ} (h : t ≤ t') (x : Fin n) (s : Loc q n) :
    loc colors age t' x s ⊆ loc colors age t x s := by
  intro j hj
  unfold loc at hj ⊢
  rw [mem_filter] at hj ⊢
  exact ⟨hj.1, hj.2.1, fun y hy hc => hj.2.2 y (lt_of_lt_of_le hy h) hc⟩

lemma subprob (t : ℕ) (x : Fin n) (K : Finset (Fin q)) (hK : K ⊆ univ.erase (colors x)) :
    ∑ s : Loc q n, wl p s * (if K ⊆ loc colors age t x s then 1 else 0) = ∏ j ∈ K, bb colors age p t j := by
  have h1 : ∀ s : Loc q n, wl p s * (if K ⊆ loc colors age t x s then (1:ℝ) else 0)
      = (W p s.1 * (if ∀ j ∈ K, s.1 j = false then 1 else 0)) *
        (W p s.2 * (if ∀ y ∈ univ.filter (fun y => (age y).val < t ∧ colors y ∈ K), s.2 y = false then 1 else 0)) := by
    intro s
    have hiff : K ⊆ loc colors age t x s ↔ (∀ j ∈ K, s.1 j = false) ∧
        (∀ y ∈ univ.filter (fun y => (age y).val < t ∧ colors y ∈ K), s.2 y = false) := by
      constructor
      · intro h
        refine ⟨fun j hj => ?_, fun y hy => ?_⟩
        · have := h hj
          unfold loc at this
          exact (mem_filter.1 this).2.1
        · rw [mem_filter] at hy
          have := h hy.2.2
          unfold loc at this
          exact (mem_filter.1 this).2.2 y hy.2.1 rfl
      · rintro ⟨h1, h2⟩ j hj
        unfold loc
        rw [mem_filter]
        refine ⟨hK hj, h1 j hj, fun y hy hc => h2 y ?_⟩
        rw [mem_filter]
        exact ⟨mem_univ _, hy, hc ▸ hj⟩
    have : (if K ⊆ loc colors age t x s then (1:ℝ) else 0)
        = (if ∀ j ∈ K, s.1 j = false then 1 else 0) *
          (if ∀ y ∈ univ.filter (fun y => (age y).val < t ∧ colors y ∈ K), s.2 y = false then 1 else 0) := by
      rw [ite_zero_mul_ite_zero, mul_one]
      exact if_congr hiff rfl rfl
    rw [this]
    unfold wl
    ring
  rw [sum_congr rfl (fun s _ => h1 s)]
  refine (sum_prod_mul
    (fun a : Fin q → Bool => W p a * (if ∀ j ∈ K, a j = false then (1:ℝ) else 0))
    (fun b : Fin n → Bool => W p b *
      (if ∀ y ∈ univ.filter (fun y => (age y).val < t ∧ colors y ∈ K), b y = false then (1:ℝ) else 0))).trans ?_
  have c1 : ∑ a : Fin q → Bool, W p a * (if ∀ j ∈ K, a j = false then (1:ℝ) else 0) = (1-p)^K.card := by
    rw [← allFalse p K]
    refine sum_congr rfl (fun a _ => ?_)
    congr 1
    exact ite_iff' Iff.rfl _ _
  have c2 : ∑ b : Fin n → Bool, W p b *
      (if ∀ y ∈ univ.filter (fun y => (age y).val < t ∧ colors y ∈ K), b y = false then (1:ℝ) else 0)
      = (1-p)^(univ.filter (fun y => (age y).val < t ∧ colors y ∈ K)).card := by
    rw [← allFalse p (univ.filter (fun y => (age y).val < t ∧ colors y ∈ K))]
    refine sum_congr rfl (fun a _ => ?_)
    congr 1
    exact ite_iff' Iff.rfl _ _
  refine (congrArg₂ (· * ·) c1 c2).trans ?_
  have h2 : (univ.filter (fun y => (age y).val < t ∧ colors y ∈ K)).card
      = ∑ j ∈ K, (univ.filter (fun y => (age y).val < t ∧ colors y = j)).card := by
    rw [card_eq_sum_card_fiberwise (f := colors) (t := K)]
    · refine sum_congr rfl (fun j hj => ?_)
      rw [filter_filter]
      congr 1
      ext y
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨⟨a, _⟩, c⟩; exact ⟨a, c⟩
      · rintro ⟨a, c⟩; exact ⟨⟨a, c ▸ hj⟩, c⟩
    · intro y hy
      exact (mem_filter.1 hy).2.2
  unfold bb
  rw [prod_pow_eq_pow_sum, sum_add_distrib, sum_const, smul_eq_mul, mul_one, h2, pow_add]

lemma dist (t : ℕ) (x : Fin n) (S : Finset (Fin q)) (hS : S ⊆ univ.erase (colors x)) :
    ∑ s : Loc q n, wl p s * (if loc colors age t x s = S then 1 else 0)
      = (∏ j ∈ S, bb colors age p t j) * ∏ j ∈ univ.erase (colors x) \ S, (1 - bb colors age p t j) := by
  set J := univ.erase (colors x) with hJ
  let α : Fin q → ℝ := fun j => if j ∈ S then 1 else 0
  let β : Fin q → ℝ := fun j => if j ∈ S then 0 else 1
  have h1 : ∀ s : Loc q n, (if loc colors age t x s = S then (1:ℝ) else 0)
      = ∑ K ∈ J.powerset, (∏ j ∈ K, (α j - β j)) * (if K ⊆ loc colors age t x s then 1 else 0) * ∏ j ∈ J \ K, β j := by
    intro s
    have hsub : loc colors age t x s ⊆ J := filter_subset _ _
    have e1 : (if loc colors age t x s = S then (1:ℝ) else 0)
        = ∏ j ∈ J, ((α j - β j) * (if j ∈ loc colors age t x s then 1 else 0) + β j) := by
      have e2 : ∀ j ∈ J, (α j - β j) * (if j ∈ loc colors age t x s then (1:ℝ) else 0) + β j
          = if (j ∈ loc colors age t x s ↔ j ∈ S) then 1 else 0 := by
        intro j _
        by_cases a : j ∈ loc colors age t x s <;> by_cases b : j ∈ S <;> simp [α, β, a, b]
      rw [prod_congr rfl e2, prod_boole]
      refine ite_iff' ?_ _ _
      constructor
      · intro h j _; rw [h]
      · intro h
        ext j
        constructor
        · intro hj; exact (h j (hsub hj)).1 hj
        · intro hj; exact (h j (hS hj)).2 hj
    rw [e1, prod_add]
    refine sum_congr rfl (fun K _ => ?_)
    rw [prod_mul_distrib, prod_boole]
    congr 2
  simp_rw [h1, mul_sum]
  rw [sum_comm]
  have h3 : ∀ K ∈ J.powerset, ∑ s : Loc q n, wl p s * ((∏ j ∈ K, (α j - β j)) * (if K ⊆ loc colors age t x s then 1 else 0) * ∏ j ∈ J \ K, β j)
      = (∏ j ∈ K, ((α j - β j) * bb colors age p t j)) * ∏ j ∈ J \ K, β j := by
    intro K hK
    rw [mem_powerset] at hK
    rw [prod_mul_distrib, ← subprob colors age p t x K hK, mul_sum, sum_mul]
    refine sum_congr rfl (fun s _ => ?_)
    ring
  rw [sum_congr rfl h3, ← prod_add, ← prod_sdiff hS, mul_comm]
  congr 1
  · refine prod_congr rfl (fun j hj => ?_)
    simp [α, β, hj]
  · refine prod_congr rfl (fun j hj => ?_)
    have : j ∉ S := (mem_sdiff.1 hj).2
    simp [α, β, this]
    ring

lemma expect (t : ℕ) (x : Fin n) (φ : Finset (Fin q) → ℝ) :
    ∑ s : Loc q n, wl p s * φ (loc colors age t x s)
      = ∑ S ∈ (univ.erase (colors x)).powerset,
        ((∏ j ∈ S, bb colors age p t j) * ∏ j ∈ univ.erase (colors x) \ S, (1 - bb colors age p t j)) * φ S := by
  have h1 : ∀ s : Loc q n, wl p s * φ (loc colors age t x s)
      = ∑ S ∈ (univ.erase (colors x)).powerset, (wl p s * (if loc colors age t x s = S then 1 else 0)) * φ S := by
    intro s
    have hm : loc colors age t x s ∈ (univ.erase (colors x)).powerset := mem_powerset.2 (filter_subset _ _)
    rw [sum_eq_single (loc colors age t x s)]
    · rw [if_pos rfl, mul_one]
    · intro S _ hS
      rw [if_neg (Ne.symm hS), mul_zero, zero_mul]
    · intro h; exact absurd hm h
  simp_rw [h1]
  rw [sum_comm]
  refine sum_congr rfl (fun S hS => ?_)
  rw [← sum_mul, dist colors age p t x S (mem_powerset.1 hS)]

open scoped Classical in
lemma live_factor (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : Fin n) (hx : (age x).val = r) (g : Finset (Fin q) → ℝ) :
    ∑ s : Loc q n, wl p s * (if H colors age x s then g (loc colors age r x s) else 0)
      = (∑ s : Loc q n, wl p s * (if H colors age x s then 1 else 0)) *
        (g ∅ + (∑ S ∈ (univ.erase (colors x)).powerset.filter (fun S => S.Nonempty),
          ((∏ j ∈ S, bb colors age p r j) * ∏ j ∈ univ.erase (colors x) \ S, (1 - bb colors age p r j)) * (g S - g ∅))
          / (if r = 0 then 1 else 1 - ∏ j ∈ univ.erase (colors x), (1 - bb colors age p (r-1) j))) := by
  set D : ℝ := if r = 0 then 1 else 1 - ∏ j ∈ univ.erase (colors x), (1 - bb colors age p (r-1) j) with hD
  have hH : ∀ s : Loc q n, H colors age x s ↔ (r = 0 ∨ loc colors age (r-1) x s ≠ ∅) := by
    intro s
    constructor
    · intro h
      by_cases h0 : r = 0
      · exact Or.inl h0
      · right
        intro he
        have := (h (r-1) (by omega) (by omega)).1 he
        omega
    · intro h t ht _
      constructor
      · intro he
        rcases h with h | h
        · omega
        · exfalso
          apply h
          have := mono colors age (show t ≤ r-1 by omega) x s
          rw [he] at this
          exact subset_empty.1 this
      · intro he; omega
  have hsub : ∀ s : Loc q n, loc colors age r x s ≠ ∅ → H colors age x s := by
    intro s hs
    rw [hH]
    by_cases h0 : r = 0
    · exact Or.inl h0
    · right
      intro he
      apply hs
      have := mono colors age (show r-1 ≤ r by omega) x s
      rw [he] at this
      exact subset_empty.1 this
  have PH : ∑ s : Loc q n, wl p s * (if H colors age x s then 1 else 0) = D := by
    by_cases h0 : r = 0
    · have : ∀ s : Loc q n, H colors age x s := fun s => (hH s).2 (Or.inl h0)
      rw [hD, if_pos h0]
      simp only [this, if_true, mul_one]
      exact wl_total p
    · rw [hD, if_neg h0]
      have e : ∀ s : Loc q n, wl p s * (if H colors age x s then (1:ℝ) else 0)
          = wl p s - wl p s * (if loc colors age (r-1) x s = ∅ then 1 else 0) := by
        intro s
        by_cases he : loc colors age (r-1) x s = ∅
        · have : ¬ H colors age x s := by
            rw [hH]; rintro (h | h)
            · exact h0 h
            · exact h he
          simp [this, he]
        · have : H colors age x s := (hH s).2 (Or.inr he)
          simp [this, he]
      simp_rw [e]
      rw [sum_sub_distrib, wl_total, dist colors age p (r-1) x ∅ (empty_subset _), prod_empty, one_mul, sdiff_empty]
  have pt : ∀ s : Loc q n, wl p s * (if H colors age x s then g (loc colors age r x s) else 0)
      = g ∅ * (wl p s * (if H colors age x s then 1 else 0)) + wl p s * (g (loc colors age r x s) - g ∅) := by
    intro s
    by_cases h : H colors age x s
    · rw [if_pos h, if_pos h]; ring
    · have : loc colors age r x s = ∅ := by
        by_contra hc
        exact h (hsub s hc)
      rw [if_neg h, if_neg h, this]; ring
  have hX : ∑ s : Loc q n, wl p s * (g (loc colors age r x s) - g ∅)
      = ∑ S ∈ (univ.erase (colors x)).powerset.filter (fun S => S.Nonempty),
          ((∏ j ∈ S, bb colors age p r j) * ∏ j ∈ univ.erase (colors x) \ S, (1 - bb colors age p r j)) * (g S - g ∅) := by
    rw [expect colors age p r x (fun S => g S - g ∅), sum_filter_of_ne]
    intro S _ hne
    rw [nonempty_iff_ne_empty]
    rintro rfl
    simp at hne
  rw [sum_congr rfl (fun s _ => pt s), sum_add_distrib, ← mul_sum, PH, ← hX]
  by_cases h0 : D = 0
  · have hz : ∑ s : Loc q n, wl p s * (g (loc colors age r x s) - g ∅) = 0 := by
      refine sum_eq_zero (fun s _ => ?_)
      by_cases he : loc colors age r x s = ∅
      · rw [he, sub_self, mul_zero]
      · have hs := hsub s he
        have := (sum_eq_zero_iff_of_nonneg (fun s _ => mul_nonneg (wl_nonneg p hp0 hp1 s)
          (by split_ifs <;> norm_num))).1 (PH.trans h0) s (mem_univ _)
        rw [if_pos hs, mul_one] at this
        rw [this, zero_mul]
    rw [hz, h0]; ring
  · rw [mul_add, mul_div_cancel₀ _ h0]; ring

def Sw (e : Fin n × Fin n) : Prop :=
  (age e.2 < age e.1 ∧ ¬ colors e.1 < colors e.2) ∨ (age e.1 < age e.2 ∧ ¬ colors e.2 < colors e.1)

open scoped Classical in
noncomputable def pm (e : Fin n × Fin n) : Fin n × Fin n := if Sw colors age e then e.swap else e

lemma pm_inv : Function.Involutive (pm colors age) := by
  intro e
  have hs : Sw colors age e.swap ↔ Sw colors age e := by
    unfold Sw; exact or_comm
  by_cases h : Sw colors age e
  · have : pm colors age e = e.swap := by unfold pm; rw [if_pos h]
    rw [this]; unfold pm; rw [if_pos (hs.2 h), Prod.swap_swap]
  · have : pm colors age e = e := by unfold pm; rw [if_neg h]
    rw [this, this]

end

lemma reindex {q n : ℕ} (p : ℝ) (π : Fin n × Fin n ≃ Fin n × Fin n)
    (F : (Fin n × Fin q → Bool) → (Fin n × Fin n → Bool) → ℝ) :
    ∑ σ1 : Fin n × Fin q → Bool, W p σ1 * ∑ σ2 : Fin n × Fin n → Bool, W p σ2 * F σ1 σ2
      = ∑ σ : Fin n → Loc q n, (∏ x, wl p (σ x)) *
          F (fun e => (σ e.1).1 e.2) (fun e => (σ (π e).1).2 (π e).2) := by
  have h1 : ∀ σ1, ∑ σ2 : Fin n × Fin n → Bool, W p σ2 * F σ1 σ2
      = ∑ ρ : Fin n × Fin n → Bool, W p ρ * F σ1 (fun e => ρ (π e)) := by
    intro σ1
    rw [← Equiv.sum_comp (Equiv.arrowCongr π.symm (Equiv.refl Bool))]
    refine sum_congr rfl (fun ρ _ => ?_)
    have e1 : (Equiv.arrowCongr π.symm (Equiv.refl Bool)) ρ = fun e => ρ (π e) := by
      funext e; simp [Equiv.arrowCongr]
    rw [e1]
    congr 1
    exact Equiv.prod_comp π (fun i => if ρ i = true then p else 1-p)
  let E : (Fin n → Loc q n) ≃ ((Fin n × Fin q → Bool) × (Fin n × Fin n → Bool)) :=
    { toFun := fun σ => (fun e => (σ e.1).1 e.2, fun e => (σ e.1).2 e.2)
      invFun := fun z x => (fun j => z.1 (x,j), fun y => z.2 (x,y))
      left_inv := fun σ => rfl
      right_inv := fun z => rfl }
  simp_rw [h1, mul_sum]
  rw [← Fintype.sum_prod_type' (f := fun (σ1 : Fin n × Fin q → Bool) (ρ : Fin n × Fin n → Bool) =>
    W p σ1 * (W p ρ * F σ1 (fun e => ρ (π e)))), ← E.sum_comp]
  refine sum_congr rfl (fun σ _ => ?_)
  have e2 : (∏ x, wl p (σ x)) = W p (E σ).1 * W p (E σ).2 := by
    unfold wl W
    rw [prod_mul_distrib, Fintype.prod_prod_type, Fintype.prod_prod_type]
    rfl
  rw [e2, mul_assoc]
  rfl

end PEqualNP.Outside.L_lib_3279

theorem PEqualNP.Outside.L_lib_3279 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ q n r : Nat, 2 ≤ q → ∀ colors : Fin n → Fin q, ∀ age : Fin n → Fin (r+1),
  ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
  let V := Fin n
  let U := (Finset.univ : Finset V)
  let Q := (Finset.univ : Finset (Fin q))
  let col : V → Fin q := colors
  let R := (U ×ˢ Q).filter (fun e => col e.1 ≠ e.2)
  let E := (U ×ˢ U).filter (fun e => col e.1 < col e.2)
  let missing := fun (a : Finset (V × Fin q)) (h : Finset (V × V)) (T : Finset V) (x : V) =>
    (Q.erase (col x)).filter (fun j => (x,j) ∉ a ∧
      ¬ ∃ y ∈ T, col y = j ∧ ((x,y) ∈ h ∨ (y,x) ∈ h))
  let pins := fun (a : Finset (V × Fin q)) (h : Finset (V × V)) (k : Nat) =>
    Nat.rec (motive := fun _ => Finset V) (∅ : Finset V)
      (fun _ T => T ∪ U.filter (fun x => missing a h T x = ∅)) k
  let wt := fun (prob : ℝ) (M l : Nat) => prob^l * (1-prob)^(M-l)
  let T := fun (t : Nat) => U.filter (fun x => (age x).val < t)
  let live := U \ T r
  let b := fun (j : Fin q) (t : Nat) => (1-p)^(1+((T t).filter (fun x => col x = j)).card)
  let denom := fun (i : Fin q) => if r = 0 then (1 : ℝ) else
    1-(Q.erase i).prod (fun j => 1-b j (r-1))
  let avg := fun (f : Finset (V × Fin q) → Finset (V × V) → ℝ) =>
    R.powerset.sum (fun a => wt p R.card a.card * E.powerset.sum (fun h =>
      if ∀ t ∈ Finset.range (r+1), pins a h t = T t then wt p E.card h.card * f a h else 0))
  ∀ g : Fin n → Finset (Fin q) → ℝ,
    avg (fun a h => live.prod (fun x => g x (missing a h (T r) x))) =
      avg (fun _ _ => 1) * live.prod (fun x =>
        let J := Q.erase (col x)
        g x ∅ + (J.powerset.filter (fun S => S.Nonempty)).sum (fun S =>
          (S.prod (fun j => b j r) * (J \ S).prod (fun j => 1-b j r)) *
            (g x S - g x ∅)) / denom (col x))) := by
  intro q n r _ colors age p hp0 hp1 V U Q col R E missing pins wt T live b denom avg g
  classical
  let π : Fin n × Fin n ≃ Fin n × Fin n := (L_lib_3279.pm_inv colors age).toPerm _
  let A : (Fin n → L_lib_3279.Loc q n) → Finset (V × Fin q) :=
    fun σ => R.filter (fun e => (σ e.1).1 e.2 = true)
  let B : (Fin n → L_lib_3279.Loc q n) → Finset (V × V) :=
    fun σ => E.filter (fun e => (σ (π e).1).2 (π e).2 = true)
  have memT : ∀ t (y : Fin n), y ∈ T t ↔ (age y).val < t := by
    intro t y
    simp only [T, U, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  have hm : ∀ σ t (x : Fin n), t ≤ (age x).val →
      missing (A σ) (B σ) (T t) x = L_lib_3279.loc colors age t x (σ x) := by
    intro σ t x ht
    ext j
    have e1 : j ∈ missing (A σ) (B σ) (T t) x ↔ j ≠ colors x ∧ ((x,j) ∉ A σ ∧
        ¬ ∃ y ∈ T t, colors y = j ∧ ((x,y) ∈ B σ ∨ (y,x) ∈ B σ)) := by
      dsimp only [missing]
      simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, Finset.mem_univ _⟩, h.2⟩⟩
    have e2 : j ∈ L_lib_3279.loc colors age t x (σ x) ↔ j ≠ colors x ∧ ((σ x).1 j = false ∧
        ∀ y, (age y).val < t → colors y = j → (σ x).2 y = false) := by
      simp only [L_lib_3279.loc, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
    rw [e1, e2]
    refine and_congr_right (fun hj => ?_)
    have r1 : (x,j) ∈ A σ ↔ (σ x).1 j = true := by
      simp only [A, R, U, Q, col, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨Ne.symm hj, h⟩⟩
    have memE : ∀ u v : Fin n, (u,v) ∈ E ↔ colors u < colors v := by
      intro u v
      simp only [E, U, col, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    have r2 : ∀ y, (age y).val < t → colors y = j →
        (((x,y) ∈ B σ ∨ (y,x) ∈ B σ) ↔ (σ x).2 y = true) := by
      intro y hy hc
      have hage : age y < age x := Fin.lt_def.2 (lt_of_lt_of_le hy ht)
      have hne : colors x ≠ colors y := by rw [hc]; exact Ne.symm hj
      have mB : ∀ u v : Fin n, (u,v) ∈ B σ ↔ colors u < colors v ∧ (σ (π (u,v)).1).2 (π (u,v)).2 = true := by
        intro u v
        simp only [B, Finset.mem_filter, memE]
      rcases lt_or_gt_of_ne hne with h | h
      · have hp : π (x,y) = (x,y) := by
          change L_lib_3279.pm colors age (x,y) = (x,y)
          unfold L_lib_3279.pm
          rw [if_neg]
          rintro (⟨_, h2⟩ | ⟨h1, _⟩)
          · exact h2 h
          · exact lt_asymm h1 hage
        rw [mB, mB, hp]
        constructor
        · rintro (⟨_, h1⟩ | ⟨h1, _⟩)
          · exact h1
          · exact absurd h1 (lt_asymm h)
        · intro h1; exact Or.inl ⟨h, h1⟩
      · have hp : π (y,x) = (x,y) := by
          change L_lib_3279.pm colors age (y,x) = (x,y)
          unfold L_lib_3279.pm
          rw [if_pos]
          · rfl
          · exact Or.inr ⟨hage, lt_asymm h⟩
        rw [mB, mB, hp]
        constructor
        · rintro (⟨h1, _⟩ | ⟨_, h1⟩)
          · exact absurd h1 (lt_asymm h)
          · exact h1
        · intro h1; exact Or.inr ⟨h, h1⟩
    rw [r1, Bool.not_eq_true]
    refine and_congr_right (fun _ => ?_)
    constructor
    · intro h y hy hc
      by_contra hb
      rw [Bool.not_eq_false] at hb
      exact h ⟨y, (memT t y).2 hy, hc, (r2 y hy hc).2 hb⟩
    · rintro h ⟨y, hy, hc, he⟩
      rw [memT] at hy
      have := (r2 y hy hc).1 he
      rw [h y hy hc] at this
      exact Bool.false_ne_true this
  have hist : ∀ σ, (∀ t ∈ Finset.range (r+1), pins (A σ) (B σ) t = T t) ↔
      (∀ x, L_lib_3279.H colors age x (σ x)) := by
    intro σ
    have step : ∀ t, (∀ y : Fin n, (y ∈ T t ∨ missing (A σ) (B σ) (T t) y = ∅) ↔ y ∈ T (t+1)) ↔
        ∀ x : Fin n, t ≤ (age x).val → (L_lib_3279.loc colors age t x (σ x) = ∅ ↔ (age x).val = t) := by
      intro t
      constructor
      · intro h x hx
        have h1 := h x
        rw [memT, memT, hm σ t x hx] at h1
        constructor
        · intro he
          have := h1.1 (Or.inr he)
          omega
        · intro he
          rcases h1.2 (by omega) with h2 | h2
          · omega
          · exact h2
      · intro h x
        rw [memT, memT]
        by_cases hx : t ≤ (age x).val
        · rw [hm σ t x hx, h x hx]
          omega
        · constructor
          · intro _; omega
          · intro _; left; omega
    have p0 : pins (A σ) (B σ) 0 = T 0 := by
      symm
      apply Finset.eq_empty_of_forall_notMem
      intro y hy
      rw [memT] at hy
      omega
    have ps : ∀ k (y : Fin n), y ∈ pins (A σ) (B σ) (k+1) ↔ y ∈ pins (A σ) (B σ) k ∨
        missing (A σ) (B σ) (pins (A σ) (B σ) k) y = ∅ := by
      intro k y
      dsimp only [pins]
      simp only [Finset.mem_union, Finset.mem_filter]
      exact or_congr Iff.rfl ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
    constructor
    · intro h x t ht hx
      have h1 := h t (Finset.mem_range.2 (by omega))
      have h2 := h (t+1) (Finset.mem_range.2 (by omega))
      refine (step t).1 (fun y => ?_) x hx
      rw [← h2, ps, h1]
    · intro h t ht
      rw [Finset.mem_range] at ht
      induction t with
      | zero => exact p0
      | succ k ih =>
        apply Finset.ext
        intro y
        rw [ps, ih (by omega)]
        exact (step k).2 (fun x hx => h x k (by omega) hx) y
  have key : ∀ f : Finset (V × Fin q) → Finset (V × V) → ℝ, avg f =
      ∑ σ : Fin n → L_lib_3279.Loc q n, (∏ x, L_lib_3279.wl p (σ x)) *
        (if ∀ x, L_lib_3279.H colors age x (σ x) then f (A σ) (B σ) else 0) := by
    intro f
    let F : Finset (V × Fin q) → Finset (V × V) → ℝ :=
      fun a h => if ∀ t ∈ Finset.range (r+1), pins a h t = T t then f a h else 0
    have h1 : avg f = ∑ a ∈ R.powerset, p^a.card*(1-p)^(R.card - a.card) *
        ∑ h ∈ E.powerset, p^h.card * (1-p)^(E.card - h.card) * F a h := by
      refine Finset.sum_congr rfl (fun a _ => ?_)
      congr 1
      refine Finset.sum_congr rfl (fun h _ => ?_)
      simp only [F, wt, mul_ite, mul_zero]
    have h2 : ∀ a, (∑ h ∈ E.powerset, p^h.card * (1-p)^(E.card - h.card) * F a h)
        = ∑ σ2 : Fin n × Fin n → Bool, L_lib_3279.W p σ2 * F a (E.filter (fun i => σ2 i = true)) := by
      intro a
      rw [L_lib_3279.marg p E (F a)]
    rw [h1]
    simp_rw [h2]
    rw [L_lib_3279.marg p R (fun a => ∑ σ2 : Fin n × Fin n → Bool, L_lib_3279.W p σ2 * F a (E.filter (fun i => σ2 i = true)))]
    have h3 := L_lib_3279.reindex (q := q) p π (fun σ1 σ2 =>
      F (R.filter (fun i => σ1 i = true)) (E.filter (fun i => σ2 i = true)))
    refine Eq.trans ?_ (h3.trans ?_)
    · refine Finset.sum_congr rfl (fun σ1 _ => ?_)
      congr 2
      all_goals first | rfl | (congr 1; exact Finset.filter_congr_decidable _ _ _) | skip
    · refine Finset.sum_congr rfl (fun σ _ => ?_)
      congr 1
      have eA : R.filter (fun i => (σ i.1).1 i.2 = true) = A σ := by
        ext i; simp only [A, Finset.mem_filter]
      have eB : E.filter (fun i => (σ (π i).1).2 (π i).2 = true) = B σ := by
        ext i; simp only [B, Finset.mem_filter]
      have : F (R.filter (fun i => (σ i.1).1 i.2 = true)) (E.filter (fun i => (σ (π i).1).2 (π i).2 = true))
          = F (A σ) (B σ) := by rw [← eA, ← eB]
      refine Eq.trans ?_ (this.trans ?_)
      · congr 1
        all_goals first | rfl | (ext i; simp only [Finset.mem_filter])
      · exact L_lib_3279.ite_iff' (hist σ) _ _
  have fac : ∀ G : Fin n → L_lib_3279.Loc q n → ℝ,
      (∑ σ : Fin n → L_lib_3279.Loc q n, (∏ x, L_lib_3279.wl p (σ x)) *
        (if ∀ x, L_lib_3279.H colors age x (σ x) then ∏ x, G x (σ x) else 0))
      = ∏ x, ∑ s, L_lib_3279.wl p s * (if L_lib_3279.H colors age x s then G x s else 0) := by
    intro G
    rw [Fintype.prod_sum (fun x s => L_lib_3279.wl p s * (if L_lib_3279.H colors age x s then G x s else 0))]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    rw [Finset.prod_mul_distrib, Finset.prod_ite_zero]
    congr 1
    exact L_lib_3279.ite_iff' (by simp) _ _
  have hlive : ∀ x : Fin n, x ∈ live ↔ (age x).val = r := by
    intro x
    have h1 : x ∈ live ↔ x ∈ U ∧ x ∉ T r := by simp only [live, Finset.mem_sdiff]
    have h2 : x ∈ U := Finset.mem_univ _
    have h3 := (age x).isLt
    rw [h1, memT]
    constructor
    · intro h
      have := h.2
      omega
    · intro h; exact ⟨h2, by omega⟩
  have lhs : avg (fun a h => live.prod (fun x => g x (missing a h (T r) x)))
      = ∏ x, ∑ s, L_lib_3279.wl p s * (if L_lib_3279.H colors age x s then
          (if x ∈ live then g x (L_lib_3279.loc colors age r x s) else 1) else 0) := by
    rw [key, ← fac]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    congr 1
    refine if_congr Iff.rfl ?_ rfl
    rw [Fintype.prod_ite_mem]
    refine Finset.prod_congr rfl (fun x hx => ?_)
    rw [hm σ r x (le_of_eq ((hlive x).1 hx).symm)]
  have one : avg (fun _ _ => 1)
      = ∏ x, ∑ s, L_lib_3279.wl p s * (if L_lib_3279.H colors age x s then (1:ℝ) else 0) := by
    rw [key, ← fac]
    simp only [Finset.prod_const_one]
  rw [lhs, one]
  refine Eq.trans ?_ (congrArg _ (Fintype.prod_ite_mem live _))
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun x _ => ?_)
  by_cases hx : x ∈ live
  · simp only [if_pos hx]
    have hx' := (hlive x).1 hx
    rw [L_lib_3279.live_factor colors age p hp0 hp1 x hx' (g x)]
    have eb : ∀ j t, b j t = L_lib_3279.bb colors age p t j := by
      intro j t
      have : (T t).filter (fun y => col y = j) = Finset.univ.filter (fun y => (age y).val < t ∧ colors y = j) := by
        ext y
        simp only [Finset.mem_filter, memT, Finset.mem_univ, true_and, col]
      simp only [b, L_lib_3279.bb]
      rw [← this]
      congr!
    simp only [denom, eb]
    congr!
  · simp only [if_neg hx, mul_one]

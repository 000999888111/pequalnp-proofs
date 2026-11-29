import Mathlib.Tactic.CongrExclamation
import Mathlib.Tactic.Convert
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

namespace PEqualNP.Outside.L_lib_2716

open Finset

/- The parent-map rearrangements adapt the tree representation in L-lib-1538 (PR 63554). -/

def IsTree {u : ℕ} (q : Fin u → Fin u) : Prop := ∀ i, (i.val = 0 ∧ q i = i) ∨ q i < i

noncomputable def Rep {S R : Type*} [Fintype S] [CommSemiring R] {k u : Nat}
    (F : Finset (Fin k) → R) (q : Fin u → Fin u) (atPort : Fin k → Fin u)
    (label : Fin k → S → Bool) (price : Fin u → S → S → R) : Prop := by
  classical
  exact ∀ X, F X = ∑ s : Fin u → S, if ∀ j, j ∈ X ↔ label j (s (atPort j)) = true then
    ∏ i, price i (s (q i)) (s i) else 0

theorem reindex {S R : Type*} [Fintype S] [CommSemiring R] {k u : Nat} {F : Finset (Fin k) → R}
    {q q' : Fin u → Fin u} {atPort atPort' : Fin k → Fin u} {label : Fin k → S → Bool}
    {price price' : Fin u → S → S → R} (e : (Fin u → S) ≃ (Fin u → S))
    (hP : ∀ s, (∏ i, price' i (e s (q' i)) (e s i)) = ∏ i, price i (s (q i)) (s i))
    (hL : ∀ s j, e s (atPort' j) = s (atPort j))
    (h : Rep F q atPort label price) : Rep F q' atPort' label price' := by
  classical
  intro X
  rw [h X]
  let t := fun (s : Fin u → S) => if ∀ j, j ∈ X ↔ label j (s (atPort' j)) = true then
    ∏ i, price' i (s (q' i)) (s i) else 0
  change _ = ∑ s, t s
  rw [← e.sum_comp t]
  apply Fintype.sum_congr
  intro s
  simp only [t, hL, hP]

theorem marginal {S R : Type*} [Fintype S] [CommSemiring R] {k n : Nat} {F : Finset (Fin k) → R}
    {q : Fin (n+1) → Fin (n+1)} {atPort : Fin k → Fin (n+1)} {price : Fin (n+1) → S → S → R}
    {q' : Fin n → Fin n} {atPort' : Fin k → Fin n} {price' : Fin n → S → S → R}
    {label : Fin k → S → Bool} (m : Fin (n+1)) (hat : ∀ j, m.succAbove (atPort' j) = atPort j)
    (hw : ∀ s : Fin n → S, (∑ a : S, ∏ i, price i ((Fin.insertNth (α := fun _ => S) m a s) (q i)) ((Fin.insertNth (α := fun _ => S) m a s) i)) =
      ∏ i, price' i (s (q' i)) (s i)) (h : Rep F q atPort label price) : Rep F q' atPort' label price' := by
  classical
  intro X
  rw [h X]
  let val := fun (s : Fin (n+1) → S) => if ∀ j, j ∈ X ↔ label j (s (atPort j)) = true then
    ∏ i, price i (s (q i)) (s i) else 0
  change (∑ s, val s) = _
  rw [← (Fin.insertNthEquiv (fun _ => S) m).sum_comp val, Fintype.sum_prod_type, Finset.sum_comm]
  apply Fintype.sum_congr
  intro s
  by_cases hX : ∀ j, j ∈ X ↔ label j (s (atPort' j)) = true
  · simpa [val, Fin.insertNthEquiv_apply, ← hat, hX] using hw s
  · simp [val, Fin.insertNthEquiv_apply, ← hat, hX]

theorem sum_one {S R : Type*} [Fintype S] [CommSemiring R] {n : Nat} (t : Fin n)
    (a : S → R) (B : S → Fin n → R) (C : Fin n → R)
    (same : ∀ s i, i ≠ t → B s i = C i) (special : ∑ s, a s * B s t = C t) :
    ∑ s, a s * ∏ i, B s i = ∏ i, C i := by
  classical
  have rest (s : S) : ∏ i ∈ univ.erase t, B s i = ∏ i ∈ univ.erase t, C i :=
    Finset.prod_congr rfl (fun i hi => same s i (Finset.mem_erase.mp hi).1)
  have value (s : S) : a s * ∏ i, B s i = (a s * B s t) * ∏ i ∈ univ.erase t, C i := by
    rw [← univ.mul_prod_erase (B s) (mem_univ t), rest, mul_assoc]
  simp_rw [value, ← Finset.sum_mul, special, Finset.mul_prod_erase _ _ (mem_univ _)]

theorem rotate {S R : Type*} [CommSemiring R] [Fintype S] {k : ℕ} {F : Finset (Fin k) → R} {n : ℕ}
    (q : Fin (n+2) → Fin (n+2)) (atPort : Fin k → Fin (n+2)) (label : Fin k → S → Bool)
    (price : Fin (n+2) → S → S → R) (hq : IsTree q) (h : Rep F q atPort label price) :
    ∃ (q' : Fin (n+2) → Fin (n+2)) (price' : Fin (n+2) → S → S → R),
      IsTree q' ∧ Rep F q' (fun j => Equiv.swap (0 : Fin (n+2)) 1 (atPort j)) label price' ∧
      (∀ i, q' i = 1 → q i = 0 ∧ i ≠ 0 ∧ i ≠ 1) := by
  classical
  have hq0 : q 0 = 0 := by
    rcases hq 0 with ⟨_, h⟩ | h
    · exact h
    · exact absurd h (Fin.not_lt_zero _)
  have hq1 : q 1 = 0 := by
    rcases hq 1 with ⟨h, _⟩ | h
    · simp at h
    · rw [Fin.lt_iff_val_lt_val] at h
      exact Fin.ext (by simp at h; simpa using h)
  have h01 : (0 : Fin (n+2)) ≠ 1 := by simp [Fin.ext_iff]
  have hbig : ∀ i : Fin (n+2), i ≠ 0 → i ≠ 1 → 2 ≤ i.val := by
    intro i h0 h1
    have a0 : i.val ≠ 0 := fun h => h0 (Fin.ext (by simpa using h))
    have a1 : i.val ≠ 1 := fun h => h1 (Fin.ext (by simpa using h))
    omega
  let q' : Fin (n+2) → Fin (n+2) := fun i =>
    if i = 0 ∨ i = 1 then 0 else Equiv.swap (0 : Fin (n+2)) 1 (q i)
  let price' : Fin (n+2) → S → S → R := fun i σ τ =>
    if i = 0 then 1 else if i = 1 then price 0 τ τ * price 1 τ σ else price i σ τ
  have hq'0 : q' 0 = 0 := by simp [q']
  have hq'1 : q' 1 = 0 := by simp [q']
  have hq'i : ∀ i, i ≠ 0 → i ≠ 1 → q' i = Equiv.swap (0 : Fin (n+2)) 1 (q i) := by
    intro i h0 h1
    simp [q', h0, h1]
  refine ⟨q', price', ?_, ?_, ?_⟩
  · intro i
    by_cases h0 : i = 0
    · left; subst h0; exact ⟨by simp, hq'0⟩
    by_cases h1 : i = 1
    · right; subst h1; rw [hq'1]; exact lt_of_le_of_ne (Fin.zero_le _) h01
    · right
      have hi2 := hbig i h0 h1
      have hlt : q i < i := by
        rcases hq i with ⟨hv, _⟩ | hlt
        · omega
        · exact hlt
      rw [hq'i i h0 h1]
      by_cases hqi0 : q i = 0
      · rw [hqi0, Equiv.swap_apply_left]
        exact Fin.lt_def.2 (by rw [Fin.val_one]; omega)
      by_cases hqi1 : q i = 1
      · rw [hqi1, Equiv.swap_apply_right]
        exact lt_of_le_of_ne (Fin.zero_le _) (fun h => h0 h.symm)
      · rw [Equiv.swap_apply_of_ne_of_ne hqi0 hqi1]; exact hlt
  · have key : ∀ s : Fin (n+2) → S,
        (∏ i, price' i (s (Equiv.swap (0 : Fin (n+2)) 1 (q' i))) (s (Equiv.swap (0 : Fin (n+2)) 1 i)))
          = ∏ i, price i (s (q i)) (s i) := by
      intro s
      have e1 : ∀ i : Fin n, (i.succ.succ : Fin (n+2)) ≠ 0 := fun i => Fin.succ_ne_zero _
      have e2 : ∀ i : Fin n, (i.succ.succ : Fin (n+2)) ≠ 1 := by
        intro i h
        have := congrArg Fin.val h
        simp at this
      have hT : ∀ i : Fin n,
          price' i.succ.succ (s (Equiv.swap (0 : Fin (n+2)) 1 (q' i.succ.succ)))
            (s (Equiv.swap (0 : Fin (n+2)) 1 i.succ.succ))
          = price i.succ.succ (s (q i.succ.succ)) (s i.succ.succ) := by
        intro i
        rw [hq'i _ (e1 i) (e2 i), Equiv.swap_apply_self,
          Equiv.swap_apply_of_ne_of_ne (e1 i) (e2 i)]
        simp only [price', e1 i, e2 i, if_false]
      have p0 : ∀ σ τ, price' 0 σ τ = 1 := fun σ τ => if_pos rfl
      have p1 : ∀ σ τ, price' 1 σ τ = price 0 τ τ * price 1 τ σ := by
        intro σ τ
        show (if (1 : Fin (n+2)) = 0 then 1 else if (1 : Fin (n+2)) = 1 then
          price 0 τ τ * price 1 τ σ else price 1 σ τ) = _
        rw [if_neg h01.symm, if_pos rfl]
      simp only [Fin.prod_univ_succ, Fin.succ_zero_eq_one, hT]
      rw [hq'0, hq'1, hq0, hq1, Equiv.swap_apply_left, Equiv.swap_apply_right, p0, p1,
        one_mul, mul_assoc]
    let e : (Fin (n+2) → S) ≃ (Fin (n+2) → S) :=
      ⟨fun s i => s (Equiv.swap 0 1 i), fun s i => s (Equiv.swap 0 1 i),
        fun s => by funext i; simp, fun s => by funext i; simp⟩
    exact reindex e key (fun s j => by simp [e]) h
  · intro i hi
    by_cases h0 : i = 0
    · subst h0; rw [hq'0] at hi; exact absurd hi h01
    by_cases h1 : i = 1
    · subst h1; rw [hq'1] at hi; exact absurd hi h01
    refine ⟨?_, h0, h1⟩
    rw [hq'i i h0 h1] at hi
    by_cases hqi0 : q i = 0
    · exact hqi0
    by_cases hqi1 : q i = 1
    · rw [hqi1, Equiv.swap_apply_right] at hi; exact absurd hi h01
    · rw [Equiv.swap_apply_of_ne_of_ne hqi0 hqi1] at hi; exact absurd hi hqi1

theorem val_le_succAbove {n : ℕ} (m : Fin (n+1)) (i : Fin n) : i.val ≤ (m.succAbove i).val := by
  unfold Fin.succAbove
  split <;> simp

/-- Remove a non-root, unmarked node with at most one child. -/
theorem remove {S R : Type*} [CommSemiring R] [Fintype S] [Nonempty S] {k : ℕ} {F : Finset (Fin k) → R}
    {n : ℕ} (q : Fin (n+1) → Fin (n+1)) (atPort : Fin k → Fin (n+1)) (label : Fin k → S → Bool)
    (price : Fin (n+1) → S → S → R) (hq : IsTree q) (h : Rep F q atPort label price)
    (m : Fin (n+1)) (hm0 : m ≠ 0) (hmk : ∀ j, atPort j ≠ m) (c : Fin (n+1))
    (hc : ∀ i, q i = m → i = m ∨ i = c) :
    ∃ (q' : Fin n → Fin n) (atPort' : Fin k → Fin n) (price' : Fin n → S → S → R),
      IsTree q' ∧ Rep F q' atPort' label price' := by
  classical
  have hmv : m.val ≠ 0 := fun hv => hm0 (Fin.ext (by simpa using hv))
  have hqm : q m < m := by
    rcases hq m with ⟨hv, _⟩ | hlt
    · exact absurd hv hmv
    · exact hlt
  obtain ⟨p', hp'⟩ := Fin.exists_succAbove_eq (ne_of_lt hqm)
  choose atPort' hat using fun j => Fin.exists_succAbove_eq (hmk j)
  let q' : Fin n → Fin n := fun i =>
    if hi : q (m.succAbove i) = m then p' else Classical.choose (Fin.exists_succAbove_eq hi)
  have hq'1 : ∀ i, q (m.succAbove i) = m → q' i = p' := fun i hi => by
    simp only [q', dif_pos hi]
  have hq'2 : ∀ i, q (m.succAbove i) ≠ m → m.succAbove (q' i) = q (m.succAbove i) :=
    fun i hi => by
      simp only [q', dif_neg hi]
      exact Classical.choose_spec (Fin.exists_succAbove_eq hi)
  have hlt_child : ∀ i, q (m.succAbove i) = m → m < m.succAbove i := by
    intro i hi
    rcases hq (m.succAbove i) with ⟨_, h2⟩ | hlt
    · exact absurd (h2.symm.trans hi) (Fin.succAbove_ne m i)
    · rwa [hi] at hlt
  have htree : IsTree q' := by
    intro i
    by_cases hi : q (m.succAbove i) = m
    · right
      rw [hq'1 i hi, ← Fin.succAbove_lt_succAbove_iff (p := m), hp']
      exact hqm.trans (hlt_child i hi)
    · rcases hq (m.succAbove i) with ⟨hv, h2⟩ | hlt
      · left
        have := val_le_succAbove m i
        refine ⟨by omega, ?_⟩
        apply Fin.succAbove_right_injective (p := m)
        rw [hq'2 i hi]; exact h2
      · right
        rw [← Fin.succAbove_lt_succAbove_iff (p := m), hq'2 i hi]
        exact hlt
  by_cases hch : q c = m ∧ c ≠ m
  · -- one child `c`
    obtain ⟨c', hc'⟩ := Fin.exists_succAbove_eq hch.2
    have hchild : ∀ i, q (m.succAbove i) = m ↔ i = c' := by
      intro i; constructor
      · intro hi
        rcases hc _ hi with h1 | h1
        · exact absurd h1 (Fin.succAbove_ne m i)
        · exact Fin.succAbove_right_injective (h1.trans hc'.symm)
      · rintro rfl; rw [hc']; exact hch.1
    have hqc' : q' c' = p' := hq'1 c' ((hchild c').2 rfl)
    let price' : Fin n → S → S → R := fun i σ τ =>
      if i = c' then ∑ a, price m σ a * price c a τ else price (m.succAbove i) σ τ
    refine ⟨q', atPort', price', htree, marginal m hat ?_ h⟩
    intro s
    simp only [Fin.prod_univ_succAbove _ m, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    apply sum_one c'
    · intro a i hi
      have hn : q (m.succAbove i) ≠ m := fun h => hi ((hchild i).1 h)
      rw [← hq'2 i hn, Fin.insertNth_apply_succAbove]
      simp [price', hi]
    · rw [← hp', hqc', hc', hch.1]
      simp [price', Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
  · have hnochild : ∀ i, q (m.succAbove i) ≠ m := by
      intro i hi
      rcases hc _ hi with h1 | h1
      · exact Fin.succAbove_ne m i h1
      · exact hch ⟨h1 ▸ hi, h1 ▸ Fin.succAbove_ne m i⟩
    have hq'3 : ∀ i, m.succAbove (q' i) = q (m.succAbove i) := fun i => hq'2 i (hnochild i)
    let price' : Fin n → S → S → R := fun i σ τ =>
      (if i = p' then ∑ a, price m τ a else 1) * price (m.succAbove i) σ τ
    refine ⟨q', atPort', price', htree, marginal m hat ?_ h⟩
    intro s
    simp only [Fin.prod_univ_succAbove _ m, ← hp', ← hq'3, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    apply sum_one p'
    · intro a i hi
      simp [price',hi]
    · simp [price', Finset.sum_mul]
theorem exists_cover_one {α : Type} [Fintype α] [DecidableEq α] (P : α → Prop) [DecidablePred P]
    (h : (univ.filter P).card ≤ 1) (d : α) : ∃ c, ∀ i, P i → i = c := by
  by_cases hne : (univ.filter P).Nonempty
  · obtain ⟨c, hc⟩ := hne
    exact ⟨c, fun i hi => Finset.card_le_one.1 h i (by simpa using hi) c hc⟩
  · exact ⟨d, fun i hi => absurd ⟨i, by simpa using hi⟩ hne⟩

theorem count_bound {u k : ℕ} (q : Fin u → Fin u) (hq : IsTree q) (atPort : Fin k → Fin u)
    (hu : 2 ≤ u)
    (h : ∀ m : Fin u, (∀ j, atPort j ≠ m) →
      3 ≤ (univ.filter (fun i => q i = m ∧ i ≠ m)).card + (if m.val = 0 then 0 else 1)) :
    u ≤ 2 * k - 2 := by
  classical
  have hroot : ∀ i : Fin u, q i = i ↔ i.val = 0 := by
    intro i; rcases hq i with ⟨h0, h1⟩ | hlt
    · exact ⟨fun _ => h0, fun _ => h1⟩
    · constructor
      · intro h; rw [h] at hlt; exact absurd hlt (lt_irrefl _)
      · intro h0; rw [Fin.lt_iff_val_lt_val] at hlt; omega
  have hZ : (univ.filter (fun i : Fin u => i.val ≠ 0)).card + 1 = u := by
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin u)))
      (fun i : Fin u => i.val ≠ 0)
    have h1 : (univ.filter (fun i : Fin u => ¬ i.val ≠ 0)).card = 1 := by
      rw [Finset.card_eq_one]; refine ⟨⟨0, by omega⟩, ?_⟩
      ext i; simp [Fin.ext_iff]
    simp only [card_univ, Fintype.card_fin] at this; omega
  have hsumch : ∑ m, (univ.filter (fun i => q i = m ∧ i ≠ m)).card
      = (univ.filter (fun i : Fin u => i.val ≠ 0)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (s := univ.filter (fun i : Fin u => i.val ≠ 0)) (f := q)
      (t := univ) (fun _ _ => mem_coe.2 (mem_univ _))]
    apply Finset.sum_congr rfl
    intro m _
    congr 1; ext i; simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun h0 => h2 ?_, h1⟩
      rw [← h1]; exact ((hroot i).2 h0).symm
    · rintro ⟨h1, h2⟩
      exact ⟨h2, fun h0 => h1 ((hroot i).1 (h2.trans h0.symm))⟩
  have hsumite : ∑ m : Fin u, (if m.val = 0 then 0 else 1)
      = (univ.filter (fun i : Fin u => i.val ≠ 0)).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro m _
    split_ifs <;> simp_all
  set M := univ.image atPort with hM
  have hMk : M.card ≤ k := by
    rw [hM]; exact (Finset.card_image_le).trans (by simp)
  have hlow : ∀ m : Fin u, (if m ∈ M then 1 else 3) ≤
      (univ.filter (fun i => q i = m ∧ i ≠ m)).card + (if m.val = 0 then 0 else 1) := by
    intro m
    by_cases hmM : m ∈ M
    · rw [if_pos hmM]
      by_cases hm0 : m.val = 0
      · rw [if_pos hm0]
        have h1 : (⟨1, by omega⟩ : Fin u) ∈ univ.filter (fun i => q i = m ∧ i ≠ m) := by
          simp only [mem_filter, mem_univ, true_and]
          rcases hq ⟨1, by omega⟩ with ⟨hv, _⟩ | hlt
          · simp at hv
          · rw [Fin.lt_iff_val_lt_val] at hlt
            refine ⟨Fin.ext (by simp at hlt; omega), fun h => ?_⟩
            rw [← h] at hm0; simp at hm0
        have := Finset.card_pos.2 ⟨_, h1⟩
        omega
      · rw [if_neg hm0]; omega
    · rw [if_neg hmM]
      exact h m (fun j hj => hmM (by rw [hM]; exact mem_image.2 ⟨j, mem_univ _, hj⟩))
  have hsum := Finset.sum_le_sum (s := univ) (fun m _ => hlow m)
  rw [Finset.sum_add_distrib, hsumch, hsumite, Finset.sum_ite] at hsum
  simp only [sum_const, smul_eq_mul, mul_one] at hsum
  have hA := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin u))) (fun m => m ∈ M)
  have hAM : (univ.filter (fun m => m ∈ M)).card ≤ M.card :=
    Finset.card_le_card (fun x hx => (mem_filter.1 hx).2)
  simp only [card_univ, Fintype.card_fin] at hA
  omega

theorem reduce {S R : Type*} [CommSemiring R] [Fintype S] [Nonempty S] {k : ℕ} (F : Finset (Fin k) → R) :
    ∀ (u : ℕ) (q : Fin u → Fin u) (atPort : Fin k → Fin u) (label : Fin k → S → Bool)
      (price : Fin u → S → S → R), 0 < u → IsTree q → Rep F q atPort label price →
    ∃ (u' : ℕ) (q' : Fin u' → Fin u') (atPort' : Fin k → Fin u') (label' : Fin k → S → Bool)
      (price' : Fin u' → S → S → R), 0 < u' ∧ u' ≤ max 1 (2*k-2) ∧ IsTree q' ∧
      Rep F q' atPort' label' price' := by
  classical
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
  intro q atPort label price hu hq h
  have hmax1 : 1 ≤ max 1 (2*k-2) := le_max_left _ _
  have hmax2 : 2*k-2 ≤ max 1 (2*k-2) := le_max_right _ _
  by_cases hsmall : u ≤ max 1 (2*k-2)
  · exact ⟨u, q, atPort, label, price, hu, hsmall, hq, h⟩
  obtain ⟨n, rfl⟩ : ∃ n, u = n + 2 := ⟨u - 2, by omega⟩
  have hex : ∃ m : Fin (n+2), (∀ j, atPort j ≠ m) ∧
      (univ.filter (fun i => q i = m ∧ i ≠ m)).card + (if m.val = 0 then 0 else 1) < 3 := by
    by_contra hcon
    push_neg at hcon
    have := count_bound q hq atPort (by omega) hcon
    omega
  obtain ⟨m, hmk, hdeg⟩ := hex
  by_cases hm0 : m = 0
  · subst hm0
    have hdeg' : (univ.filter (fun i => q i = 0 ∧ i ≠ 0)).card ≤ 2 := by
      rw [if_pos (by simp)] at hdeg; omega
    have hq1 : q 1 = 0 := by
      rcases hq 1 with ⟨h, _⟩ | h
      · simp at h
      · rw [Fin.lt_iff_val_lt_val] at h
        exact Fin.ext (by simp at h; simpa using h)
    have h01 : (1 : Fin (n+2)) ≠ 0 := by simp [Fin.ext_iff]
    have hsub : univ.filter (fun i => q i = 0 ∧ i ≠ 0 ∧ i ≠ 1) ⊆
        (univ.filter (fun i => q i = 0 ∧ i ≠ 0)).erase 1 := by
      intro i hi
      simp only [mem_filter, mem_univ, true_and, mem_erase] at hi ⊢
      exact ⟨hi.2.2, hi.1, hi.2.1⟩
    have hmem : (1 : Fin (n+2)) ∈ univ.filter (fun i => q i = 0 ∧ i ≠ 0) := by
      simp only [mem_filter, mem_univ, true_and]; exact ⟨hq1, h01⟩
    have hcard := (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem hmem)
    obtain ⟨c, hc⟩ := exists_cover_one (fun i => q i = 0 ∧ i ≠ 0 ∧ i ≠ 1) (by omega) 0
    obtain ⟨q', price', hq', h', hq'ch⟩ := rotate q atPort label price hq h
    obtain ⟨q'', atPort'', price'', hq'', h''⟩ := remove q' _ label price' hq' h' 1 h01
      (fun j hj => hmk j (by
        have := congrArg (Equiv.swap (0 : Fin (n+2)) 1) hj
        simpa using this))
      c (fun i hi => by
        obtain ⟨a, b, d⟩ := hq'ch i hi
        exact Or.inr (hc i ⟨a, b, d⟩))
    exact ih (n+1) (by omega) q'' atPort'' label price'' (by omega) hq'' h''
  · have hmv : m.val ≠ 0 := fun hv => hm0 (Fin.ext (by simpa using hv))
    have hdeg' : (univ.filter (fun i => q i = m ∧ i ≠ m)).card ≤ 1 := by
      simp only [hmv, if_false] at hdeg; omega
    obtain ⟨c, hc⟩ := exists_cover_one (fun i => q i = m ∧ i ≠ m) hdeg' 0
    obtain ⟨q'', atPort'', price'', hq'', h''⟩ := remove q atPort label price hq h m hm0 hmk c
      (fun i hi => by
        by_cases him : i = m
        · exact Or.inl him
        · exact Or.inr (hc i ⟨hi, him⟩))
    exact ih (n+1) (by omega) q'' atPort'' label price'' (by omega) hq'' h''

theorem normalized {S : Type*} [Nonempty S] (n : Nat) :
    ∀ (q : Fin n → Fin n) (c : Fin n → S → S → Nat) (K : Nat), IsTree q →
      (∀ s : Fin n → S, K ≤ ∑ i, c i (s (q i)) (s i)) →
      ∃ g : Fin n → S → S → Nat, ∀ s : Fin n → S,
        (∑ i, g i (s (q i)) (s i)) + K = ∑ i, c i (s (q i)) (s i) := by
  classical
  induction n with
  | zero =>
    intro q c K hq low
    have hk := low (fun i => Fin.elim0 i)
    simp at hk
    exact ⟨c, fun s => by simp [hk]⟩
  | succ n ih =>
    intro q c K hq low
    cases n with
    | zero =>
      refine ⟨fun i a b => c i a b - K, ?_⟩
      intro s
      have h := low s
      have add (f : Fin 1 → Nat) : (∑ i, f i) = f 0 := Fin.sum_univ_one f
      rw [add (fun i => c i (s (q i)) (s i))] at h
      rw [add (fun i => c i (s (q i)) (s i) - K), add (fun i => c i (s (q i)) (s i))]
      omega
    | succ n =>
      let z := Fin.last (n+1)
      have before (i : Fin (n+2)) : q i ≤ i := by
        rcases hq i with ⟨_,h⟩ | h
        · exact h.le
        · exact h.le
      have parent_lt : (q z).val < n+1 := by
        rcases hq z with ⟨h,_⟩ | h
        · simp [z] at h
        · exact h
      let p : Fin (n+1) := ⟨(q z).val, parent_lt⟩
      let q' : Fin (n+1) → Fin (n+1) := fun i => ⟨(q i.castSucc).val, by
        have h := before i.castSucc
        exact lt_of_le_of_lt h i.isLt⟩
      have hp : p.castSucc = q z := Fin.ext rfl
      have hq' (i : Fin (n+1)) : (q' i).castSucc = q i.castSucc := Fin.ext rfl
      have ht : IsTree q' := by
        intro i
        rcases hq i.castSucc with ⟨h0, heq⟩ | hlt
        · exact Or.inl ⟨h0, Fin.ext (congrArg (@Fin.val (n+2)) heq)⟩
        · exact Or.inr hlt
      have ex (a : S) : ∃ z₀ : Nat, ∃ b : S, c z a b = z₀ :=
        ⟨_, Classical.choice (inferInstance : Nonempty S), rfl⟩
      let μ := fun a : S => Nat.find (ex a)
      have least (a b : S) : μ a ≤ c z a b := Nat.find_min' (ex a) ⟨b,rfl⟩
      let c' := fun (i : Fin (n+1)) (a b : S) => c i.castSucc a b + if i = p then μ b else 0
      have ha (s : Fin (n+1) → S) : (∑ i, c' i (s (q' i)) (s i)) =
          (∑ i, c i.castSucc (s (q' i)) (s i)) + μ (s p) := by
        simp [c', Finset.sum_add_distrib]
      have lower (s : Fin (n+1) → S) : K ≤ ∑ i, c' i (s (q' i)) (s i) := by
        obtain ⟨b,hb⟩ := Nat.find_spec (ex (s p))
        have hk := low (Fin.snoc s b)
        rw [Fin.sum_univ_castSucc] at hk
        simpa only [← hq', ← hp, Fin.snoc_castSucc, Fin.snoc_last, ← hb, ha, z, μ] using hk
      obtain ⟨g,hg⟩ := ih q' c' K ht lower
      refine ⟨Fin.lastCases (fun a b => c z a b - μ a) g, ?_⟩
      intro s
      let s' : Fin (n+1) → S := fun i => s i.castSucc
      have h := hg s'
      rw [ha] at h
      rw [Fin.sum_univ_castSucc _ , Fin.sum_univ_castSucc (fun i => c i (s (q i)) (s i))]
      simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
      have hcost := least (s (q z)) (s z)
      dsimp [s'] at h
      simp only [hq', hp] at h
      change (∑ i : Fin (n+1), g i (s (q i.castSucc)) (s i.castSucc)) +
        (c z (s (q z)) (s z) - μ (s (q z))) + K = (∑ i : Fin (n+1), c i.castSucc (s (q i.castSucc)) (s i.castSucc)) + c z (s (q z)) (s z)
      omega

theorem code_exists {α : Type} [DecidableEq α] (B : Finset α) (w : ℕ) (hB : B.card ≤ w) :
    ∃ f : Fin (2^w) → Finset α, (∀ τ, f τ ⊆ B) ∧ ∀ A, A ⊆ B → ∃ τ, f τ = A := by
  classical
  have hP : B.powerset.card ≤ 2^w := by
    rw [Finset.card_powerset]; exact Nat.pow_le_pow_right (by norm_num) hB
  refine ⟨fun τ => if h : τ.val < B.powerset.card then (B.powerset.equivFin.symm ⟨τ.val, h⟩).val
    else ∅, ?_, ?_⟩
  · intro τ
    dsimp only
    split_ifs with h
    · exact Finset.mem_powerset.1 (B.powerset.equivFin.symm ⟨τ.val, h⟩).2
    · exact Finset.empty_subset _
  · intro A hA
    have hAP : A ∈ B.powerset := Finset.mem_powerset.2 hA
    refine ⟨⟨(B.powerset.equivFin ⟨A, hAP⟩).val,
      lt_of_lt_of_le (B.powerset.equivFin ⟨A, hAP⟩).2 hP⟩, ?_⟩
    dsimp only
    split_ifs with h
    · simp
    · exact absurd (B.powerset.equivFin ⟨A, hAP⟩).2 h

def validCover {N : Nat} (G : Finset (Fin N × Fin N)) (on off C : Finset (Fin N)) : Prop :=
  (∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧ on ⊆ C ∧ Disjoint C off

noncomputable def series {N k : Nat} (G : Finset (Fin N × Fin N)) (on off : Finset (Fin N))
    (weight : Fin N → Nat) (port : Fin k → Fin N) (K : Nat) (X : Finset (Fin k)) : PowerSeries Nat := by
  classical
  exact ∑ C ∈ univ.filter (fun C => validCover G on off C ∧ ∀ j, j ∈ X ↔ port j ∈ C),
    PowerSeries.monomial (C.sum weight - K) 1

theorem stepA (N k w t K : ℕ) (G : Finset (Fin N × Fin N)) (weight : Fin N → ℕ)
    (port : Fin k → Fin N) (on off : Finset (Fin N)) (par : Fin t → Fin t) (bag : Fin t → Finset (Fin N))
    (hpar : IsTree par) (hcard : ∀ i, (bag i).card ≤ w)
    (hhome : ∀ v, ∃ h, v ∈ bag h ∧ ∀ i, v ∈ bag i → h ≤ i ∧ (i ≠ h → v ∈ bag (par i)))
    (hedge : ∀ e ∈ G, ∃ i, e.1 ∈ bag i ∧ e.2 ∈ bag i)
    (hK : ∀ C, validCover G on off C → K ≤ C.sum weight) :
    ∃ (loc : Fin k → Fin t) (label : Fin k → Fin (2^w) → Bool)
      (price : Fin t → Fin (2^w) → Fin (2^w) → PowerSeries Nat), Rep (series G on off weight port K) par loc label price := by
  classical
  let S := Fin (2^w)
  choose home hh1 hh2 using hhome
  choose dec hdec subcode using fun i => code_exists (bag i) w (hcard i)
  let enc (i : Fin t) (C : Finset (Fin N)) : S := Classical.choose (subcode i (C ∩ bag i) inter_subset_right)
  have henc (i) (C) : dec i (enc i C) = C ∩ bag i := Classical.choose_spec (subcode i (C ∩ bag i) inter_subset_right)
  let encode := fun (C : Finset (Fin N)) (i : Fin t) => enc i C
  let decode := fun (s : Fin t → S) => univ.filter (fun v => v ∈ dec (home v) (s (home v)))
  have hleft (C) : decode (encode C) = C := by ext v; simp [decode, encode, henc, hh1]
  let legal := fun (i : Fin t) (σ τ : S) =>
    (∀ e ∈ G, e.1 ∈ bag i → e.2 ∈ bag i → e.1 ∈ dec i τ ∨ e.2 ∈ dec i τ) ∧
    (∀ v ∈ bag i, v ∈ on → v ∈ dec i τ) ∧ (∀ v ∈ dec i τ, v ∉ off) ∧
    (∀ v ∈ bag i, v ∈ bag (par i) → (v ∈ dec i τ ↔ v ∈ dec (par i) σ)) ∧ enc i (dec i τ) = τ
  let goodS := fun s : Fin t → S => ∀ i, legal i (s (par i)) (s i)
  have goodEncode (C) (hC : validCover G on off C) : goodS (encode C) := by
    intro i
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro e he h1 h2
      rcases hC.1 e he with h | h <;> simp [encode, henc, h, h1, h2]
    · intro v hv hvon; simp [encode,henc,hv,hC.2.1 hvon]
    · intro v hv; exact Finset.disjoint_left.mp hC.2.2 (by simpa [encode,henc] using (Finset.mem_inter.mp (henc i C ▸ hv)).1)
    · intro v hv hvp; simp [encode,henc,hv,hvp]
    · change enc i (dec i (enc i C)) = enc i C
      rw [henc]
      unfold enc
      congr 2 <;> simp
  have glued (s : Fin t → S) (hs : goodS s) (i : Fin t) (v : Fin N) (hv : v ∈ bag i) :
      v ∈ dec i (s i) ↔ v ∈ decode s := by
    generalize hn : i.val = n
    induction n using Nat.strong_induction_on generalizing i with
    | _ n ih =>
      by_cases h : i = home v
      · subst i; simp [decode]
      · have hlt : par i < i := by
          rcases hpar i with ⟨h0,_⟩ | hlt
          · exfalso; apply h
            apply le_antisymm _ (hh2 v i hv).1
            rw [Fin.le_def]; omega
          · exact hlt
        have hp := (hh2 v i hv).2 h
        exact ((hs i).2.2.2.1 v hv hp).trans (ih _ (hn ▸ hlt) _ hp rfl)
  have goodDecode (s : Fin t → S) (hs : goodS s) : validCover G on off (decode s) := by
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      obtain ⟨i,h1,h2⟩ := hedge e he
      exact ((hs i).1 e he h1 h2).imp (glued s hs i _ h1).mp (glued s hs i _ h2).mp
    · intro v hv; exact (glued s hs _ _ (hh1 v)).1 ((hs _).2.1 v (hh1 v) hv)
    · apply Finset.disjoint_left.mpr
      intro v hv; exact (hs _).2.2.1 v ((glued s hs _ _ (hh1 v)).2 hv)
  have restrict (s : Fin t → S) (hs : goodS s) (i) : (decode s) ∩ bag i = dec i (s i) := by
    ext v
    exact ⟨fun h => (glued s hs i v (mem_inter.mp h).2).2 (mem_inter.mp h).1,
      fun h => mem_inter.mpr ⟨(glued s hs i v (hdec i _ h)).1 h, hdec i _ h⟩⟩
  have hright (s) (hs : goodS s) : encode (decode s) = s := by
    funext i
    have h : enc i (decode s) = enc i (dec i (s i)) := by
      unfold enc
      congr 2 <;> simp [restrict s hs i, inter_eq_left.mpr (hdec i _)]
    exact h.trans (hs i).2.2.2.2
  let c := fun i (a b : S) => if legal i a b then ((dec i b).filter (fun v => home v = i)).sum weight else K
  have total (s) (hs : goodS s) : (∑ i, c i (s (par i)) (s i)) = (decode s).sum weight := by
    have hf (i : Fin t) : (dec i (s i)).filter (fun v => home v = i) = (decode s).filter (fun v => home v = i) := by
      rw [← restrict s hs i]; ext v
      simp only [mem_filter, mem_inter]; constructor
      · rintro ⟨⟨h,_⟩,q⟩; exact ⟨h,q⟩
      · rintro ⟨h,q⟩; exact ⟨⟨h,q ▸ hh1 v⟩,q⟩
    have hv (i) : legal i (s (par i)) (s i) := hs i
    simp only [c, hv, ↓reduceIte, hf, Finset.sum_fiberwise]
  have low (s : Fin t → S) : K ≤ ∑ i, c i (s (par i)) (s i) := by
    by_cases hs : goodS s
    · rw [total s hs]; exact hK _ (goodDecode s hs)
    · change ¬∀ i, _ at hs
      obtain ⟨i,hi⟩ := not_forall.mp hs
      calc K = c i (s (par i)) (s i) := by simp [c,hi]
        _ ≤ _ := Finset.single_le_sum (fun j _ => Nat.zero_le (c j (s (par j)) (s j))) (mem_univ i)
  obtain ⟨g,hg⟩ := normalized t par c K hpar low
  let loc := fun j => home (port j)
  let label := fun j a => decide (port j ∈ dec (loc j) a)
  let price := fun i a b => if legal i a b then PowerSeries.monomial (g i a b) (1 : Nat) else 0
  refine ⟨loc,label,price,?_⟩
  intro X
  let pins := fun s : Fin t → S => ∀ j, j ∈ X ↔ label j (s (loc j)) = true
  have hpin (s : Fin t → S) : pins s ↔ ∀ j, j ∈ X ↔ port j ∈ decode s := by simp [pins,decode,label,loc]
  have hw (s) (hs : goodS s) : (∏ i, price i (s (par i)) (s i)) = PowerSeries.monomial ((decode s).sum weight - K) 1 := by
    have hc := (hg s).trans (total s hs)
    have hdeg : (∑ i, g i (s (par i)) (s i)) = (decode s).sum weight - K := by omega
    have hv (i) : legal i (s (par i)) (s i) := hs i
    simp only [price, hv, ↓reduceIte]
    rw [PowerSeries.prod_monomial, hdeg]; simp
  have hz (s) (hs : ¬goodS s) : (∏ i, price i (s (par i)) (s i)) = 0 := by
    change ¬∀ i, _ at hs
    obtain ⟨i,hi⟩ := not_forall.mp hs
    exact Finset.prod_eq_zero (mem_univ i) (by simp [price,hi])
  change series G on off weight port K X = ∑ s : Fin t → S, if pins s then ∏ i, price i (s (par i)) (s i) else 0
  trans ∑ s ∈ univ.filter (fun s => goodS s ∧ pins s), PowerSeries.monomial ((decode s).sum weight - K) 1
  · unfold series
    apply Finset.sum_nbij' encode decode
    · intro C hC; obtain ⟨hv,hx⟩ := (mem_filter.mp hC).2
      exact mem_filter.mpr ⟨mem_univ _,goodEncode C hv,(hpin _).2 (by simpa only [hleft] using hx)⟩
    · intro s hs; obtain ⟨hv,hx⟩ := (mem_filter.mp hs).2
      exact mem_filter.mpr ⟨mem_univ _,goodDecode s hv,(hpin s).1 hx⟩
    · intro C _; exact hleft C
    · intro s hs; exact hright s (mem_filter.mp hs).2.1
    · intro C _; rw [hleft]
  · rw [Finset.sum_filter]
    apply Fintype.sum_congr
    intro s
    by_cases hs : goodS s <;> by_cases hp : pins s <;> simp [hs,hp,hw,hz]

open scoped Classical

theorem product_coeff {u r : Nat} (f : Fin u → PowerSeries Nat) (h : Fin (r+1)) :
    PowerSeries.coeff h.val (∏ i, f i) = ∑ d : Fin u → Fin (r+1),
      if (∑ i, (d i).val) = h.val then ∏ i, PowerSeries.coeff (d i).val (f i) else 0 := by
  classical
  rw [PowerSeries.coeff_prod, ← Finset.sum_filter]
  let narrow (l : Fin u →₀ Nat) (hl : l ∈ finsuppAntidiag univ h.val) (i : Fin u) : Fin (r+1) :=
    ⟨l i, lt_of_le_of_lt ((Finset.single_le_sum (fun j _ => Nat.zero_le (l j)) (mem_univ i)).trans
      (Finset.mem_finsuppAntidiag.mp hl).1.le) h.isLt⟩
  let wide (d : Fin u → Fin (r+1)) : Fin u →₀ Nat := Finsupp.equivFunOnFinite.symm (fun i => (d i).val)
  refine Finset.sum_bij' narrow (fun d _ => wide d) ?_ ?_ ?_ ?_ ?_
  · intro l hl
    exact mem_filter.mpr ⟨mem_univ _, (Finset.mem_finsuppAntidiag.mp hl).1⟩
  · intro d hd
    exact Finset.mem_finsuppAntidiag.mpr ⟨(mem_filter.mp hd).2, subset_univ _⟩
  · intro l hl
    ext i
    rfl
  · intro d hd
    funext i
    rfl
  · intro l hl; rfl

theorem cap_product {u B : Nat} (a : Fin u → Nat) (h : ∏ i, a i ≤ B) :
    ∏ i, min (a i) B = ∏ i, a i := by
  classical
  by_cases hz : ∃ i, a i = 0
  · obtain ⟨i,hi⟩ := hz
    rw [Finset.prod_eq_zero (f := a) (mem_univ i) hi,
      Finset.prod_eq_zero (f := fun i => min (a i) B) (mem_univ i) (by simp [hi])]
  · apply Finset.prod_congr rfl
    intro i _
    have hpos (j : Fin u) : 0 < a j := Nat.pos_of_ne_zero (fun h => hz ⟨j,h⟩)
    have hprod : 0 < (∏ j ∈ univ.erase i, a j) := Finset.prod_pos (fun j _ => hpos j)
    rw [← univ.mul_prod_erase a (mem_univ i)] at h
    exact min_eq_left ((Nat.le_mul_of_pos_right _ hprod).trans h)

theorem series_coeff {N k : Nat} (G : Finset (Fin N × Fin N)) (on off : Finset (Fin N))
    (weight : Fin N → Nat) (port : Fin k → Fin N) (K h : Nat) (X : Finset (Fin k))
    (low : ∀ C, validCover G on off C → K ≤ C.sum weight) :
    PowerSeries.coeff h (series G on off weight port K X) =
    (univ.filter (fun C => validCover G on off C ∧ C.sum weight = K+h ∧ ∀ j, j ∈ X ↔ port j ∈ C)).card := by
  classical
  simp only [series, map_sum, PowerSeries.coeff_monomial]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_id, Finset.filter_filter]
  congr 1
  ext C
  simp only [mem_filter, mem_univ,true_and]
  constructor
  · rintro ⟨⟨hv,hx⟩,hh⟩; have := low C hv; exact ⟨hv,by omega,hx⟩
  · rintro ⟨hv,hh,hx⟩; exact ⟨⟨hv,hx⟩,by omega⟩

theorem emit {N k w u r : Nat} (G : Finset (Fin N × Fin N)) (on off : Finset (Fin N))
    (weight : Fin N → Nat) (port : Fin k → Fin N) (K : Nat)
    (q : Fin u → Fin u) (loc : Fin k → Fin u) (label : Fin k → Fin (2^w) → Bool)
    (price : Fin u → Fin (2^w) → Fin (2^w) → PowerSeries Nat)
    (rep : Rep (series G on off weight port K) q loc label price)
    (low : ∀ C, validCover G on off C → K ≤ C.sum weight) :
    ∃ coeff : Fin u → Fin (2^w) → Fin (2^w) → Fin (r+1) → Nat,
      (∀ i a b h, coeff i a b h ≤ 2^N) ∧ ∀ (X : Finset (Fin k)) (h : Fin (r+1)),
      (univ.filter (fun C => validCover G on off C ∧ C.sum weight = K+h.val ∧ ∀ j, j ∈ X ↔ port j ∈ C)).card =
      ∑ s : Fin u → Fin (2^w), if ∀ j, j ∈ X ↔ label j (s (loc j)) = true then
        ∑ d : Fin u → Fin (r+1), if (∑ i, (d i).val) = h.val then ∏ i, coeff i (s (q i)) (s i) (d i) else 0 else 0 := by
  classical
  let f := fun i a b (h : Fin (r+1)) => PowerSeries.coeff h.val (price i a b)
  refine ⟨fun i a b h => min (f i a b h) (2^N), fun _ _ _ _ => min_le_right _ _, ?_⟩
  intro X h
  let rows := univ.filter (fun C => validCover G on off C ∧ C.sum weight = K+h.val ∧ ∀ j, j ∈ X ↔ port j ∈ C)
  let pin := fun s : Fin u → Fin (2^w) => ∀ j, j ∈ X ↔ label j (s (loc j)) = true
  let term := fun (s : Fin u → Fin (2^w)) (d : Fin u → Fin (r+1)) =>
    if (∑ i, (d i).val) = h.val then ∏ i, f i (s (q i)) (s i) (d i) else 0
  have hcoef : rows.card = ∑ s : Fin u → Fin (2^w), if pin s then ∑ d, term s d else 0 := by
    rw [← series_coeff G on off weight port K h.val X low, rep X, map_sum]
    apply Fintype.sum_congr
    intro s
    by_cases hs : pin s
    · simp only [pin] at hs
      simp [hs, pin, term, f, product_coeff _ h]
    · simp [hs, pin] at *
  rw [show (univ.filter (fun C => validCover G on off C ∧ C.sum weight = K+h.val ∧ ∀ j, j ∈ X ↔ port j ∈ C)).card = _ from hcoef]
  apply Fintype.sum_congr
  intro s
  by_cases hs : pin s
  · change (if pin s then _ else _) = (if pin s then _ else _)
    rw [ite_eq_left hs, ite_eq_left hs]
    apply Fintype.sum_congr
    intro d
    by_cases hd : (∑ i, (d i).val) = h.val
    · simp only [term,hd,↓reduceIte]
      symm
      apply cap_product
      have h1 := Finset.single_le_sum (fun j _ => Nat.zero_le (term s j)) (mem_univ d)
      have h2 := Finset.single_le_sum (fun j _ => Nat.zero_le (if pin j then ∑ d, term j d else 0)) (mem_univ s)
      have hb : rows.card ≤ 2^N := by simpa [Fintype.card_finset] using rows.card_le_univ
      simp only [term,hd,↓reduceIte] at h1
      rw [ite_eq_left hs, ← hcoef] at h2
      exact h1.trans (h2.trans hb)
    · simp [term,hd]
  · change (if pin s then _ else _) = (if pin s then _ else _)
    simp [hs]


end PEqualNP.Outside.L_lib_2716

theorem PEqualNP.Outside.L_lib_2716 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let tree := fun {d : Nat} (p : Fin d → Fin d) =>
    ∀ i, (i.val = 0 ∧ p i = i) ∨ p i < i
  ∀ (N k w t K r : Nat) (G : Finset (Fin N × Fin N)) (weight : Fin N → Nat)
      (port : Fin k → Fin N) (on off : Finset (Fin N))
      (par : Fin t → Fin t) (bag : Fin t → Finset (Fin N)),
    0 < t → tree par → (∀ i, (bag i).card ≤ w) →
    (∀ v, ∃ j, v ∈ bag j ∧ ∀ i, v ∈ bag i → j ≤ i ∧ (i ≠ j → v ∈ bag (par i))) →
    (∀ e ∈ G, ∃ i, e.1 ∈ bag i ∧ e.2 ∈ bag i) →
    let valid := fun (C : Finset (Fin N)) =>
      (∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧ on ⊆ C ∧ Disjoint C off
    (∀ C, valid C → K ≤ C.sum weight) →
    let S := Fin (2^w)
    let H := Fin (r+1)
    ∃ (u : Nat) (q : Fin u → Fin u) (loc : Fin k → Fin u)
        (label : Fin k → S → Bool) (coeff : Fin u → S → S → H → Nat),
      0 < u ∧ u ≤ max 1 (2*k-2) ∧ tree q ∧
      (∀ i a b h, coeff i a b h ≤ 2^N) ∧
      ∀ (X : Finset (Fin k)) (h : H),
        ((Finset.univ : Finset (Finset (Fin N))).filter (fun C =>
          valid C ∧ C.sum weight = K + h.val ∧
          ∀ j, j ∈ X ↔ port j ∈ C)).card =
        ∑ s : Fin u → S,
          if ∀ j, j ∈ X ↔ label j (s (loc j)) = true then
            ∑ d : Fin u → H, if (∑ i, (d i).val) = h.val then
              ∏ i, coeff i (s (q i)) (s i) (d i)
            else 0
          else 0 := by
  classical
  intro tree N k w t K r G weight port on off par bag ht hpar hwidth hhomes hedges valid low S H
  obtain ⟨loc,label,price,hrep⟩ := PEqualNP.Outside.L_lib_2716.stepA N k w t K G weight port on off par bag hpar hwidth hhomes hedges low
  obtain ⟨u,q,loc',label',price',hu,hsize,hq,hrep'⟩ := PEqualNP.Outside.L_lib_2716.reduce _ t par loc label price ht hpar hrep
  obtain ⟨cf,hcf,hcount⟩ := PEqualNP.Outside.L_lib_2716.emit (r := r) G on off weight port K q loc' label' price' hrep' low
  refine ⟨u,q,loc',label',cf,hu,hsize,hq,hcf,?_⟩
  intro X h
  convert! hcount X h using 1 <;> congr!

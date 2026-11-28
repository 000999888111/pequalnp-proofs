import PEqualNP.Defs
import Mathlib

namespace PEqualNP.Outside.L_lib_1538_aux

open Finset

/-- Rooted tree on `Fin u` given by a parent map: the root is `0`, every other parent is smaller. -/
def IsTree {u : ℕ} (q : Fin u → Fin u) : Prop := ∀ i, (i.val = 0 ∧ q i = i) ∨ q i < i

/-- A min-sum tree represents the predicate `F` on visible words and budgets. -/
def Rep {S : Type} {k : ℕ} (F : Finset (Fin k) → ℕ → Prop) {u : ℕ} (q : Fin u → Fin u)
    (atPort : Fin k → Fin u) (label : Fin k → S → Bool) (price : Fin u → S → S → WithTop ℕ) :
    Prop :=
  ∀ (X : Finset (Fin k)) (b : ℕ), F X b ↔
    ∃ s : Fin u → S, (∑ i, price i (s (q i)) (s i)) ≤ (b : WithTop ℕ) ∧
      ∀ j, j ∈ X ↔ label j (s (atPort j)) = true

theorem rep_transfer {S : Type} {k : ℕ} {F : Finset (Fin k) → ℕ → Prop} {u u' : ℕ}
    {q : Fin u → Fin u} {atPort : Fin k → Fin u} {label : Fin k → S → Bool}
    {price : Fin u → S → S → WithTop ℕ}
    {q' : Fin u' → Fin u'} {atPort' : Fin k → Fin u'} {label' : Fin k → S → Bool}
    {price' : Fin u' → S → S → WithTop ℕ}
    (h1 : ∀ s : Fin u → S, ∃ s' : Fin u' → S,
      (∑ i, price' i (s' (q' i)) (s' i)) ≤ (∑ i, price i (s (q i)) (s i)) ∧
      ∀ j, label' j (s' (atPort' j)) = label j (s (atPort j)))
    (h2 : ∀ s' : Fin u' → S, ∃ s : Fin u → S,
      (∑ i, price i (s (q i)) (s i)) ≤ (∑ i, price' i (s' (q' i)) (s' i)) ∧
      ∀ j, label j (s (atPort j)) = label' j (s' (atPort' j)))
    (h : Rep F q atPort label price) : Rep F q' atPort' label' price' := by
  intro X b
  rw [h X b]
  constructor
  · rintro ⟨s, hs, hX⟩
    obtain ⟨s', hs', hl⟩ := h1 s
    exact ⟨s', hs'.trans hs, fun j => by rw [hl j]; exact hX j⟩
  · rintro ⟨s', hs', hX⟩
    obtain ⟨s, hs, hl⟩ := h2 s'
    exact ⟨s, hs.trans hs', fun j => by rw [hl j]; exact hX j⟩

/-- Swap the root with node `1`. -/
theorem rotate {S : Type} {k : ℕ} {F : Finset (Fin k) → ℕ → Prop} {n : ℕ}
    (q : Fin (n+2) → Fin (n+2)) (atPort : Fin k → Fin (n+2)) (label : Fin k → S → Bool)
    (price : Fin (n+2) → S → S → WithTop ℕ) (hq : IsTree q) (h : Rep F q atPort label price) :
    ∃ (q' : Fin (n+2) → Fin (n+2)) (price' : Fin (n+2) → S → S → WithTop ℕ),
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
  let price' : Fin (n+2) → S → S → WithTop ℕ := fun i σ τ =>
    if i = 0 then 0 else if i = 1 then price 0 τ τ + price 1 τ σ else price i σ τ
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
        (∑ i, price' i (s (Equiv.swap (0 : Fin (n+2)) 1 (q' i))) (s (Equiv.swap (0 : Fin (n+2)) 1 i)))
          = ∑ i, price i (s (q i)) (s i) := by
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
      have p0 : ∀ σ τ, price' 0 σ τ = 0 := fun σ τ => if_pos rfl
      have p1 : ∀ σ τ, price' 1 σ τ = price 0 τ τ + price 1 τ σ := by
        intro σ τ
        show (if (1 : Fin (n+2)) = 0 then 0 else if (1 : Fin (n+2)) = 1 then
          price 0 τ τ + price 1 τ σ else price 1 σ τ) = _
        rw [if_neg h01.symm, if_pos rfl]
      simp only [Fin.sum_univ_succ, Fin.succ_zero_eq_one, hT]
      rw [hq'0, hq'1, hq0, hq1, Equiv.swap_apply_left, Equiv.swap_apply_right, p0, p1,
        zero_add, add_assoc]
    refine rep_transfer ?_ ?_ h
    · intro s
      refine ⟨fun i => s (Equiv.swap (0 : Fin (n+2)) 1 i), le_of_eq (key s), fun j => ?_⟩
      simp only [Equiv.swap_apply_self]
    · intro s'
      refine ⟨fun i => s' (Equiv.swap (0 : Fin (n+2)) 1 i), ?_, fun j => ?_⟩
      · have := key (fun i => s' (Equiv.swap (0 : Fin (n+2)) 1 i))
        simp only [Equiv.swap_apply_self] at this
        exact le_of_eq this.symm
      · rfl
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
theorem remove {S : Type} [Fintype S] [Nonempty S] {k : ℕ} {F : Finset (Fin k) → ℕ → Prop}
    {n : ℕ} (q : Fin (n+1) → Fin (n+1)) (atPort : Fin k → Fin (n+1)) (label : Fin k → S → Bool)
    (price : Fin (n+1) → S → S → WithTop ℕ) (hq : IsTree q) (h : Rep F q atPort label price)
    (m : Fin (n+1)) (hm0 : m ≠ 0) (hmk : ∀ j, atPort j ≠ m) (c : Fin (n+1))
    (hc : ∀ i, q i = m → i = m ∨ i = c) :
    ∃ (q' : Fin n → Fin n) (atPort' : Fin k → Fin n) (price' : Fin n → S → S → WithTop ℕ),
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
    let price' : Fin n → S → S → WithTop ℕ := fun i σ τ =>
      if i = c' then univ.inf (fun ρ => price m σ ρ + price c ρ τ)
      else price (m.succAbove i) σ τ
    refine ⟨q', atPort', price', htree, rep_transfer ?_ ?_ h⟩
    · intro s
      refine ⟨fun i => s (m.succAbove i), ?_, fun j => by simp only [hat]⟩
      rw [Fin.sum_univ_succAbove _ m]
      have hterm : ∀ i, price' i (s (m.succAbove (q' i))) (s (m.succAbove i)) ≤
          price (m.succAbove i) (s (q (m.succAbove i))) (s (m.succAbove i)) +
            (if i = c' then price m (s (q m)) (s m) else 0) := by
        intro i
        by_cases hi : i = c'
        · rw [hi, hqc', hp', hc', hch.1]
          simp only [price', if_pos rfl]
          rw [add_comm]
          exact Finset.inf_le (f := fun ρ => price m (s (q m)) ρ + price c ρ (s c)) (mem_univ (s m))
        · have h1 : q (m.succAbove i) ≠ m := fun h => hi ((hchild i).1 h)
          simp only [price', hi, if_false, add_zero, hq'2 i h1, le_refl]
      calc _ ≤ ∑ i, (price (m.succAbove i) (s (q (m.succAbove i))) (s (m.succAbove i)) +
            (if i = c' then price m (s (q m)) (s m) else 0)) :=
            Finset.sum_le_sum (fun i _ => hterm i)
        _ = _ := by
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
            simp only [mem_univ, if_true]
            rw [add_comm]
    · intro s'
      obtain ⟨ρ0, -, hρ0⟩ := Finset.exists_mem_eq_inf univ univ_nonempty
        (fun ρ => price m (s' p') ρ + price c ρ (s' c'))
      let s : Fin (n+1) → S := Fin.insertNth m ρ0 s'
      have hsm : s m = ρ0 := Fin.insertNth_apply_same _ _ _
      have hsa : ∀ i, s (m.succAbove i) = s' i := fun i => Fin.insertNth_apply_succAbove _ _ _ _
      refine ⟨s, ?_, fun j => by rw [← hat j, hsa]⟩
      rw [Fin.sum_univ_succAbove _ m]
      have hterm : ∀ i,
          price (m.succAbove i) (s (q (m.succAbove i))) (s (m.succAbove i)) +
            (if i = c' then price m (s (q m)) (s m) else 0)
          = price' i (s' (q' i)) (s' i) := by
        intro i
        by_cases hi : i = c'
        · rw [hi, hqc', ← hp', (hchild c').2 rfl, hsm, hsa, hsa, hc']
          simp only [price', if_pos rfl, ite_true]
          rw [hρ0, add_comm]
        · have h1 : q (m.succAbove i) ≠ m := fun h => hi ((hchild i).1 h)
          rw [← hq'2 i h1, hsa, hsa]
          simp only [price', hi, if_false, add_zero]
      calc _ = ∑ i, (price (m.succAbove i) (s (q (m.succAbove i))) (s (m.succAbove i)) +
            (if i = c' then price m (s (q m)) (s m) else 0)) := by
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
            simp only [mem_univ, if_true]
            rw [add_comm]
        _ ≤ _ := le_of_eq (Finset.sum_congr rfl (fun i _ => hterm i))
  · -- leaf
    have hnochild : ∀ i, q (m.succAbove i) ≠ m := by
      intro i hi
      rcases hc _ hi with h1 | h1
      · exact Fin.succAbove_ne m i h1
      · exact hch ⟨h1 ▸ hi, h1 ▸ Fin.succAbove_ne m i⟩
    have hq'3 : ∀ i, m.succAbove (q' i) = q (m.succAbove i) := fun i => hq'2 i (hnochild i)
    let price' : Fin n → S → S → WithTop ℕ := fun i σ τ =>
      price (m.succAbove i) σ τ + if i = p' then univ.inf (fun ρ => price m τ ρ) else 0
    refine ⟨q', atPort', price', htree, rep_transfer ?_ ?_ h⟩
    · intro s
      refine ⟨fun i => s (m.succAbove i), ?_, fun j => by simp only [hat]⟩
      rw [Fin.sum_univ_succAbove _ m]
      simp only [price', Finset.sum_add_distrib, hq'3, Finset.sum_ite_eq', mem_univ, if_true, hp']
      rw [add_comm]
      exact add_le_add (Finset.inf_le (f := fun ρ => price m (s (q m)) ρ) (mem_univ (s m))) le_rfl
    · intro s'
      obtain ⟨ρ0, -, hρ0⟩ := Finset.exists_mem_eq_inf univ univ_nonempty
        (fun ρ => price m (s' p') ρ)
      refine ⟨Fin.insertNth m ρ0 s', ?_, fun j => by rw [← hat j, Fin.insertNth_apply_succAbove]⟩
      rw [Fin.sum_univ_succAbove _ m]
      simp only [price', Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, if_true,
        Fin.insertNth_apply_same, ← hp', ← hq'3, Fin.insertNth_apply_succAbove, hρ0]
      rw [add_comm]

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

theorem reduce {S : Type} [Fintype S] [Nonempty S] {k : ℕ} (F : Finset (Fin k) → ℕ → Prop) :
    ∀ (u : ℕ) (q : Fin u → Fin u) (atPort : Fin k → Fin u) (label : Fin k → S → Bool)
      (price : Fin u → S → S → WithTop ℕ), 0 < u → IsTree q → Rep F q atPort label price →
    ∃ (u' : ℕ) (q' : Fin u' → Fin u') (atPort' : Fin k → Fin u') (label' : Fin k → S → Bool)
      (price' : Fin u' → S → S → WithTop ℕ), 0 < u' ∧ u' ≤ max 1 (2*k-2) ∧ IsTree q' ∧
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

theorem stepA (N k w t : ℕ) (G : Finset (Fin N × Fin N)) (weight : Fin N → ℕ)
    (port : Fin k → Fin N) (on off : Finset (Fin N)) (par : Fin t → Fin t)
    (bag : Fin t → Finset (Fin N))
    (hpar : IsTree par) (hcard : ∀ i, (bag i).card ≤ w)
    (hhome : ∀ v, ∃ h, v ∈ bag h ∧ ∀ i, v ∈ bag i → h ≤ i ∧ (i ≠ h → v ∈ bag (par i)))
    (hedge : ∀ e ∈ G, ∃ i, e.1 ∈ bag i ∧ e.2 ∈ bag i) :
    ∃ (atPort : Fin k → Fin t) (label : Fin k → Fin (2^w) → Bool)
      (price : Fin t → Fin (2^w) → Fin (2^w) → WithTop ℕ),
      Rep (fun X b => ∃ C : Finset (Fin N), (∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧ on ⊆ C ∧
        Disjoint C off ∧ C.sum weight ≤ b ∧ ∀ j, j ∈ X ↔ port j ∈ C) par atPort label price := by
  classical
  choose home hh1 hh2 using hhome
  choose dec hdec1 hdec2 using fun i => code_exists (bag i) w (hcard i)
  let valid : Fin t → Fin (2^w) → Fin (2^w) → Prop := fun i σ τ =>
    (∀ e ∈ G, e.1 ∈ bag i → e.2 ∈ bag i → e.1 ∈ dec i τ ∨ e.2 ∈ dec i τ) ∧
    (∀ v ∈ bag i, v ∈ on → v ∈ dec i τ) ∧ (∀ v ∈ dec i τ, v ∉ off) ∧
    (∀ v ∈ bag i, v ∈ bag (par i) → (v ∈ dec i τ ↔ v ∈ dec (par i) σ))
  let price : Fin t → Fin (2^w) → Fin (2^w) → WithTop ℕ := fun i σ τ =>
    if valid i σ τ then ((((dec i τ).filter (fun v => home v = i)).sum weight : ℕ) : WithTop ℕ)
    else ⊤
  refine ⟨fun j => home (port j), fun j τ => decide (port j ∈ dec (home (port j)) τ), price, ?_⟩
  intro X b
  constructor
  · rintro ⟨C, hcov, hon, hoff, hw, hX⟩
    have hs : ∀ i, ∃ τ, dec i τ = C ∩ bag i := fun i => hdec2 i _ Finset.inter_subset_right
    choose s hs using hs
    refine ⟨s, ?_, ?_⟩
    · have hval : ∀ i, valid i (s (par i)) (s i) := by
        intro i
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro e he h1 h2
          rw [hs i]
          rcases hcov e he with h | h
          · exact Or.inl (Finset.mem_inter.2 ⟨h, h1⟩)
          · exact Or.inr (Finset.mem_inter.2 ⟨h, h2⟩)
        · intro v hv hvon; rw [hs i]; exact Finset.mem_inter.2 ⟨hon hvon, hv⟩
        · intro v hv; rw [hs i] at hv; exact Finset.disjoint_left.1 hoff (Finset.mem_inter.1 hv).1
        · intro v hv hvp; rw [hs i, hs (par i)]; simp [hv, hvp]
      have hprice : ∀ i, price i (s (par i)) (s i) =
          (((C.filter (fun v => home v = i)).sum weight : ℕ) : WithTop ℕ) := by
        intro i
        simp only [price, if_pos (hval i)]
        congr 2
        rw [hs i]; ext v; simp only [mem_filter, mem_inter]; constructor
        · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hh1 v⟩, h2⟩
      simp only [hprice]
      first
        | rw [← Nat.cast_sum, Finset.sum_fiberwise C home weight]
        | rw [← WithTop.coe_sum, Finset.sum_fiberwise C home weight]
      exact_mod_cast hw
    · intro j
      rw [hX j]
      simp [hs, hh1]
  · rintro ⟨s, hsum, hX⟩
    have hfin : ∀ i, price i (s (par i)) (s i) ≠ ⊤ := by
      intro i htop
      have : ∑ i, price i (s (par i)) (s i) = ⊤ := WithTop.sum_eq_top.2 ⟨i, mem_univ _, htop⟩
      rw [this] at hsum
      exact absurd hsum (by simp)
    have hval : ∀ i, valid i (s (par i)) (s i) := by
      intro i
      by_contra hv
      exact hfin i (by simp only [price, if_neg hv])
    let C : Finset (Fin N) := univ.filter (fun v => v ∈ dec (home v) (s (home v)))
    have glue : ∀ (n : ℕ) (i : Fin t), i.val = n → ∀ v, v ∈ bag i →
        (v ∈ dec i (s i) ↔ v ∈ C) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
      intro i hin v hv
      by_cases hiv : i = home v
      · subst hiv; simp [C]
      · have hpi : par i < i := by
          rcases hpar i with ⟨h0, _⟩ | hlt
          · exfalso; apply hiv
            have := (hh2 v i hv).1
            apply le_antisymm _ this
            rw [Fin.le_iff_val_le_val]; omega
          · exact hlt
        rw [(hval i).2.2.2 v hv ((hh2 v i hv).2 hiv)]
        exact ih (par i).val (by rw [← hin]; exact hpi) (par i) rfl v ((hh2 v i hv).2 hiv)
    have glue' : ∀ i v, v ∈ bag i → (v ∈ dec i (s i) ↔ v ∈ C) := fun i => glue i.val i rfl
    refine ⟨C, ?_, ?_, ?_, ?_, ?_⟩
    · intro e he
      obtain ⟨i, h1, h2⟩ := hedge e he
      rcases (hval i).1 e he h1 h2 with h | h
      · exact Or.inl ((glue' i _ h1).1 h)
      · exact Or.inr ((glue' i _ h2).1 h)
    · intro v hv
      exact (glue' (home v) v (hh1 v)).1 ((hval (home v)).2.1 v (hh1 v) hv)
    · rw [Finset.disjoint_left]
      intro v hv
      have : v ∈ dec (home v) (s (home v)) := by simpa [C] using hv
      exact (hval (home v)).2.2.1 v this
    · have hprice : ∀ i, price i (s (par i)) (s i) =
          (((C.filter (fun v => home v = i)).sum weight : ℕ) : WithTop ℕ) := by
        intro i
        simp only [price, if_pos (hval i)]
        congr 2
        ext v; simp only [mem_filter]; constructor
        · rintro ⟨h1, h2⟩; exact ⟨(glue' i v (hdec1 i _ h1)).1 h1, h2⟩
        · rintro ⟨h1, h2⟩; subst h2; exact ⟨(glue' _ v (hh1 v)).2 h1, rfl⟩
      simp only [hprice] at hsum
      first
        | rw [← Nat.cast_sum, Finset.sum_fiberwise C home weight] at hsum
        | rw [← WithTop.coe_sum, Finset.sum_fiberwise C home weight] at hsum
      exact_mod_cast hsum
    · intro j
      rw [hX j]
      simp only [decide_eq_true_eq]
      exact glue' _ _ (hh1 (port j))

end PEqualNP.Outside.L_lib_1538_aux

theorem PEqualNP.Outside.L_lib_1538 :
    let tree := fun {t : Nat} (p : Fin t → Fin t) =>
      ∀ i, (i.val = 0 ∧ p i = i) ∨ p i < i
    ∀ (N k w t : Nat) (G : Finset (Fin N × Fin N)) (weight : Fin N → Nat)
      (port : Fin k → Fin N) (on off : Finset (Fin N))
      (par : Fin t → Fin t) (bag : Fin t → Finset (Fin N)),
      0 < t → tree par → (∀ i, (bag i).card ≤ w) →
      (∀ v, ∃ h, v ∈ bag h ∧ ∀ i, v ∈ bag i → h ≤ i ∧ (i ≠ h → v ∈ bag (par i))) →
      (∀ e ∈ G, ∃ i, e.1 ∈ bag i ∧ e.2 ∈ bag i) →
      let S := Fin (2^w)
      ∃ (u : Nat) (q : Fin u → Fin u) (atPort : Fin k → Fin u)
        (label : Fin k → S → Bool) (price : Fin u → S → S → WithTop Nat),
        0 < u ∧ u ≤ max 1 (2*k-2) ∧ tree q ∧ ∀ (X : Finset (Fin k)) (b : Nat),
          (∃ C : Finset (Fin N), (∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧ on ⊆ C ∧
            Disjoint C off ∧ C.sum weight ≤ b ∧ ∀ j, j ∈ X ↔ port j ∈ C) ↔
          ∃ s : Fin u → S, (∑ i, price i (s (q i)) (s i)) ≤ (b : WithTop Nat) ∧
            ∀ j, j ∈ X ↔ label j (s (atPort j)) = true := by
  intro tree N k w t G weight port on off par bag ht hpar hcard hhome hedge S
  obtain ⟨atPort, label, price, h⟩ :=
    PEqualNP.Outside.L_lib_1538_aux.stepA N k w t G weight port on off par bag hpar hcard hhome
      hedge
  haveI : Nonempty (Fin (2^w)) := ⟨⟨0, by positivity⟩⟩
  obtain ⟨u, q, atPort', label', price', hu, hle, hq, h'⟩ :=
    PEqualNP.Outside.L_lib_1538_aux.reduce _ t par atPort label price ht hpar h
  exact ⟨u, q, atPort', label', price', hu, hle, hq, h'⟩

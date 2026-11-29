import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1920

open Classical

noncomputable def brk {α : Type} (R : α → α → Prop) : List α → ℕ
  | a :: b :: l => (if R a b then 0 else 1) + brk R (b :: l)
  | _ => 0

theorem brk_cons_le {α : Type} (R : α → α → Prop) (u : α) (L : List α) :
    brk R (u :: L) ≤ (if L = [] then 0 else 1) + brk R L := by
  cases L with
  | nil => simp [brk]
  | cons b l => simp only [brk]; split_ifs <;> simp_all

theorem brk_cons_eq {α : Type} (R : α → α → Prop) (u w : α) (L : List α)
    (hw : L.head? = some w) (h : R u w) : brk R (u :: L) = brk R L := by
  cases L with
  | nil => simp at hw
  | cons b l =>
    simp at hw; subst hw; simp [brk, h]

theorem brk_count {α : Type} (R : α → α → Prop) (L : List α) :
    (Finset.univ.filter (fun i : Fin L.length => ∃ j : Fin L.length,
      j.val = i.val + 1 ∧ ¬ R (L.get i) (L.get j))).card = brk R L := by
  induction L with
  | nil => simp [brk]
  | cons a l ih =>
    cases l with
    | nil =>
      simp only [brk]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ ⟨j, hj, _⟩
      have := i.isLt; have := j.isLt; simp at *
    | cons b l' =>
      simp only [brk]
      rw [Finset.card_filter, ← ih, Finset.card_filter]
      erw [Fin.sum_univ_succ]
      congr 1
      · have e : (∃ j : Fin (b :: l').length.succ, j.val = (0:Fin (b :: l').length.succ).val + 1 ∧
            ¬ R ((a :: b :: l').get 0) ((a :: b :: l').get j)) ↔ ¬ R a b := by
          constructor
          · rintro ⟨j, hj, hr⟩
            have : j = 1 := Fin.ext (by simp at hj ⊢; omega)
            subst this; simpa using hr
          · intro hr; exact ⟨1, by simp, by simpa using hr⟩
        split_ifs with h1 h2 h2
        · exact absurd h2 (e.mp h1)
        · rfl
        · rfl
        · exact absurd (e.mpr h2) h1
      · apply Finset.sum_congr rfl
        intro i _
        apply if_congr _ rfl rfl
        constructor
        · rintro ⟨j, hj, hr⟩
          have hj0 : j.val ≠ 0 := by simp at hj; omega
          refine ⟨⟨j.val - 1, by have := j.isLt; simp at this ⊢; omega⟩, by simp at hj ⊢; omega, ?_⟩
          have : j = Fin.succ ⟨j.val - 1, by have := j.isLt; simp at this ⊢; omega⟩ :=
            Fin.ext (by simp; omega)
          rw [this] at hr; simpa using hr
        · rintro ⟨j, hj, hr⟩
          exact ⟨j.succ, by simp [hj], by simpa using hr⟩

def inc {m h : ℕ} (word : Fin (2*m) → Fin m) (P : Fin h → Finset (Fin (2*m)))
    (T : Finset (Fin m)) : Finset (Fin h) :=
  Finset.univ.filter (fun j => ∃ x ∈ P j, word x ∈ T)

def tch {m : ℕ} (word : Fin (2*m) → Fin m) (a b : Fin m) : Prop :=
  ∃ x y : Fin (2*m), y.val = (x.val+1) % (2*m) ∧
    ((word x = a ∧ word y = b) ∨ (word x = b ∧ word y = a))

theorem odd_one {m h : ℕ} (word : Fin (2*m) → Fin m) (P : Fin h → Finset (Fin (2*m)))
    (hP : ∀ j, (P j).card ≤ 1 ∨ ∃ x y : Fin (2*m), y.val = (x.val+1) % (2*m) ∧ P j = {x,y})
    (S : Finset (Fin m)) (j : Fin h)
    (ho : ((P j).filter (fun x => word x ∈ S)).card % 2 = 1) :
    ∃ x, (P j).filter (fun x => word x ∈ S) = {x} := by
  apply Finset.card_eq_one.mp
  have h2 : (P j).card ≤ 2 := by
    rcases hP j with h | ⟨x, y, _, e⟩
    · omega
    · rw [e]; exact Finset.card_le_two
  have := Finset.card_filter_le (P j) (fun x => word x ∈ S)
  omega

theorem pair_lem {m h : ℕ} (word : Fin (2*m) → Fin m) (P : Fin h → Finset (Fin (2*m)))
    (hP : ∀ j, (P j).card ≤ 1 ∨ ∃ x y : Fin (2*m), y.val = (x.val+1) % (2*m) ∧ P j = {x,y})
    (j : Fin h) (x z : Fin (2*m)) (hx : x ∈ P j) (hz : z ∈ P j) (hxz : x ≠ z) :
    P j = {x, z} ∧ tch word (word x) (word z) := by
  rcases hP j with h1 | ⟨x', y', hf, e⟩
  · exact absurd (Finset.card_le_one.mp h1 x hx z hz) hxz
  · rw [e] at hx hz ⊢
    simp at hx hz
    rcases hx with rfl | rfl <;> rcases hz with rfl | rfl
    · exact absurd rfl hxz
    · exact ⟨rfl, x, z, hf, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨Finset.pair_comm _ _, z, x, hf, Or.inr ⟨rfl, rfl⟩⟩
    · exact absurd rfl hxz

theorem claim_of {m h : ℕ} (word : Fin (2*m) → Fin m) (P : Fin h → Finset (Fin (2*m)))
    (hP : ∀ j, (P j).card ≤ 1 ∨ ∃ x y : Fin (2*m), y.val = (x.val+1) % (2*m) ∧ P j = {x,y})
    (cut : ∀ S : Finset (Fin m), S.Nonempty → 2 ≤ (Finset.univ.filter (fun j =>
      ((P j).filter (fun x => word x ∈ S)).card % 2 = 1)).card)
    (T : Finset (Fin m))
    (H2 : ∀ u ∈ T, ∀ j0, (∀ x ∈ P j0, word x ∈ T → word x = u) →
      ∃ L : List (Fin m), L.Nodup ∧ (∀ a, a ∈ L ↔ a ∈ T) ∧ L.head? = some u ∧
        T.card + brk (tch word) L ≤ ((inc word P T).erase j0).card) :
    ∃ L : List (Fin m), L.Nodup ∧ (∀ a, a ∈ L ↔ a ∈ T) ∧
      T.card + (if T.Nonempty then 1 else 0) + brk (tch word) L ≤ (inc word P T).card := by
  by_cases hT : T.Nonempty
  · have hc := cut T hT
    obtain ⟨j, hj⟩ : (Finset.univ.filter (fun j =>
        ((P j).filter (fun x => word x ∈ T)).card % 2 = 1)).Nonempty := by
      rw [← Finset.card_pos]; omega
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    obtain ⟨x, hx⟩ := odd_one word P hP T j hj
    have hxm : x ∈ (P j).filter (fun x => word x ∈ T) := by rw [hx]; simp
    simp only [Finset.mem_filter] at hxm
    obtain ⟨L, h1, h2, _, h4⟩ := H2 (word x) hxm.2 j (by
      intro y hy hyT
      have : y ∈ (P j).filter (fun x => word x ∈ T) := by simp [hy, hyT]
      rw [hx] at this; simp at this; rw [this])
    have hjinc : j ∈ inc word P T := by
      simp only [inc, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨x, hxm⟩
    rw [Finset.card_erase_of_mem hjinc] at h4
    have : 0 < (inc word P T).card := Finset.card_pos.mpr ⟨j, hjinc⟩
    refine ⟨L, h1, h2, ?_⟩
    simp only [hT, ite_true]; omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hT
    subst hT
    exact ⟨[], by simp, by simp, by simp [brk]⟩

theorem claim2 {m h : ℕ} (word : Fin (2*m) → Fin m) (P : Fin h → Finset (Fin (2*m)))
    (hP : ∀ j, (P j).card ≤ 1 ∨ ∃ x y : Fin (2*m), y.val = (x.val+1) % (2*m) ∧ P j = {x,y})
    (cut : ∀ S : Finset (Fin m), S.Nonempty → 2 ≤ (Finset.univ.filter (fun j =>
      ((P j).filter (fun x => word x ∈ S)).card % 2 = 1)).card) :
    ∀ n, ∀ T : Finset (Fin m), T.card = n → ∀ u ∈ T, ∀ j0,
      (∀ x ∈ P j0, word x ∈ T → word x = u) →
      ∃ L : List (Fin m), L.Nodup ∧ (∀ a, a ∈ L ↔ a ∈ T) ∧ L.head? = some u ∧
        T.card + brk (tch word) L ≤ ((inc word P T).erase j0).card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro T hTn u hu j0 hj0
  have hc := cut {u} (by simp)
  obtain ⟨j1, hj1, hne⟩ : ∃ j1, ((P j1).filter (fun x => word x ∈ ({u} : Finset (Fin m)))).card
      % 2 = 1 ∧ j1 ≠ j0 := by
    by_contra hcon
    push Not at hcon
    have hs : (Finset.univ.filter (fun j =>
        ((P j).filter (fun x => word x ∈ ({u} : Finset (Fin m)))).card % 2 = 1)) ⊆ {j0} := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simpa using hcon j hj
    have := Finset.card_le_card hs
    simp only [Finset.card_singleton] at this
    omega
  obtain ⟨x, hx⟩ := odd_one word P hP {u} j1 hj1
  have hxm : x ∈ P j1 ∧ word x = u := by
    have : x ∈ (P j1).filter (fun x => word x ∈ ({u} : Finset (Fin m))) := by rw [hx]; simp
    simpa using this
  have hTpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨u, hu⟩
  have hTe : (T.erase u).card + 1 = T.card := by rw [Finset.card_erase_of_mem hu]; omega
  have hT'card : (T.erase u).card < n := by omega
  have hj1inc : j1 ∈ inc word P T := by
    simp only [inc, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨x, hxm.1, hxm.2 ▸ hu⟩
  have hj0T' : j0 ∉ inc word P (T.erase u) := by
    simp only [inc, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, not_exists,
      not_and]
    intro y hy hyu hyT
    exact hyu (hj0 y hy hyT)
  have incsub : inc word P (T.erase u) ⊆ inc word P T := by
    intro j
    simp only [inc, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    rintro ⟨y, hy, _, h2⟩
    exact ⟨y, hy, h2⟩
  have hj1e : j1 ∈ (inc word P T).erase j0 := Finset.mem_erase.mpr ⟨hne, hj1inc⟩
  have hpos : 0 < ((inc word P T).erase j0).card := Finset.card_pos.mpr ⟨j1, hj1e⟩
  have hmem : ∀ L' : List (Fin m), (∀ a, a ∈ L' ↔ a ∈ T.erase u) →
      ∀ a, a ∈ u :: L' ↔ a ∈ T := by
    intro L' h2 a
    rw [List.mem_cons, h2, Finset.mem_erase]
    by_cases hau : a = u
    · subst hau; simp [hu]
    · simp [hau]
  have hnd : ∀ L' : List (Fin m), L'.Nodup → (∀ a, a ∈ L' ↔ a ∈ T.erase u) →
      (u :: L').Nodup := by
    intro L' h1 h2
    refine List.nodup_cons.mpr ⟨fun hh => ?_, h1⟩
    have := (h2 u).mp hh
    simp at this
  by_cases hcase : ∃ z ∈ P j1, word z ∈ T ∧ word z ≠ u
  · obtain ⟨z, hz, hzT, hzu⟩ := hcase
    have hxz : x ≠ z := by rintro rfl; exact hzu hxm.2
    obtain ⟨hPj1, htch⟩ := pair_lem word P hP j1 x z hxm.1 hz hxz
    rw [hxm.2] at htch
    obtain ⟨L', h1, h2, h3, h4⟩ := ih (T.erase u).card hT'card (T.erase u) rfl (word z)
      (Finset.mem_erase.mpr ⟨hzu, hzT⟩) j1 (by
        intro y hy hyT'
        rw [hPj1] at hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact absurd hxm.2 (Finset.mem_erase.mp hyT').1
        · rfl)
    refine ⟨u :: L', hnd L' h1 h2, hmem L' h2, by simp, ?_⟩
    rw [brk_cons_eq _ u (word z) L' h3 htch]
    have hsub : (inc word P (T.erase u)).erase j1 ⊆ ((inc word P T).erase j0).erase j1 := by
      intro j hj
      rw [Finset.mem_erase] at hj ⊢
      refine ⟨hj.1, Finset.mem_erase.mpr ⟨fun e => hj0T' (e ▸ hj.2), incsub hj.2⟩⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hj1e] at this
    omega
  · push Not at hcase
    obtain ⟨L', h1, h2, h4⟩ := claim_of word P hP cut (T.erase u)
      (fun v hv j hj => ih (T.erase u).card hT'card (T.erase u) rfl v hv j hj)
    refine ⟨u :: L', hnd L' h1 h2, hmem L' h2, by simp, ?_⟩
    have hb := brk_cons_le (tch word) u L'
    have hL' : (if L' = [] then 0 else 1) = (if (T.erase u).Nonempty then 1 else 0) := by
      by_cases hT' : (T.erase u).Nonempty
      · have : L' ≠ [] := by
          obtain ⟨v, hv⟩ := hT'
          intro e
          have := (h2 v).mpr hv
          simp [e] at this
        simp [hT', this]
      · have : L' = [] := by
          rw [List.eq_nil_iff_forall_not_mem]
          intro v hv
          exact hT' ⟨v, (h2 v).mp hv⟩
        simp [hT', this]
    have hj1T' : j1 ∉ inc word P (T.erase u) := by
      simp only [inc, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, not_exists,
        not_and]
      intro y hy hyu hyT
      exact hyu (hcase y hy hyT)
    have hsub : inc word P (T.erase u) ⊆ ((inc word P T).erase j0).erase j1 := by
      intro j hj
      refine Finset.mem_erase.mpr ⟨fun e => hj1T' (e ▸ hj), Finset.mem_erase.mpr
        ⟨fun e => hj0T' (e ▸ hj), incsub hj⟩⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hj1e] at this
    omega

theorem claim_all {m h : ℕ} (word : Fin (2*m) → Fin m) (P : Fin h → Finset (Fin (2*m)))
    (hP : ∀ j, (P j).card ≤ 1 ∨ ∃ x y : Fin (2*m), y.val = (x.val+1) % (2*m) ∧ P j = {x,y})
    (cut : ∀ S : Finset (Fin m), S.Nonempty → 2 ≤ (Finset.univ.filter (fun j =>
      ((P j).filter (fun x => word x ∈ S)).card % 2 = 1)).card) (T : Finset (Fin m)) :
    ∃ L : List (Fin m), L.Nodup ∧ (∀ a, a ∈ L ↔ a ∈ T) ∧
      T.card + (if T.Nonempty then 1 else 0) + brk (tch word) L ≤ (inc word P T).card :=
  claim_of word P hP cut T (fun u hu j0 hj0 => claim2 word P hP cut T.card T rfl u hu j0 hj0)

theorem brk_count' {α : Type} (R : α → α → Prop) (L : List α) (n : ℕ) (hn : L.length = n) :
    (Finset.univ.filter (fun i : Fin n => ∃ j : Fin n,
      j.val = i.val + 1 ∧ ¬ R (L.get (Fin.cast hn.symm i)) (L.get (Fin.cast hn.symm j)))).card
      = brk R L := by
  subst hn
  simpa using brk_count R L

theorem cut_of {m h : ℕ} (word : Fin (2*m) → Fin m) (P : Fin h → Finset (Fin (2*m)))
    (hw : ∀ a, (Finset.univ.filter (fun x => word x = a)).card = 2)
    (hW : ∀ (U : Finset (Fin (2*m))) (π ρ : Equiv.Perm (Fin (2*m))),
      (∀ i, word (π i) = word i) → (∀ i, word (ρ i) = word i) →
      U.image (fun i => π i) ≠ U.image (fun i => ρ i) →
      2 ≤ (Finset.univ.filter (fun j => ((U.image (fun i => π i)) ∩ P j).card % 2 ≠
        ((U.image (fun i => ρ i)) ∩ P j).card % 2)).card)
    (S : Finset (Fin m)) (hS : S.Nonempty) :
    2 ≤ (Finset.univ.filter (fun j =>
      ((P j).filter (fun x => word x ∈ S)).card % 2 = 1)).card := by
  have hpq : ∀ a, ∃ x y, x ≠ y ∧ Finset.univ.filter (fun x => word x = a) = {x, y} :=
    fun a => Finset.card_eq_two.mp (hw a)
  choose p q hpq using hpq
  have wp : ∀ a, word (p a) = a := by
    intro a
    have : p a ∈ Finset.univ.filter (fun x => word x = a) := by rw [(hpq a).2]; simp
    simpa using this
  have wq : ∀ a, word (q a) = a := by
    intro a
    have : q a ∈ Finset.univ.filter (fun x => word x = a) := by rw [(hpq a).2]; simp
    simpa using this
  have hor : ∀ x, x = p (word x) ∨ x = q (word x) := by
    intro x
    have : x ∈ Finset.univ.filter (fun y => word y = word x) := by simp
    rw [(hpq (word x)).2] at this
    simpa using this
  let r : Fin (2*m) → Fin (2*m) := fun x =>
    if word x ∈ S then (if x = p (word x) then q (word x) else p (word x)) else x
  have wr : ∀ x, word (r x) = word x := by
    intro x
    simp only [r]
    split_ifs <;> simp [wp, wq]
  have hinv : Function.Involutive r := by
    intro x
    have h1 := wr x
    simp only [r] at h1 ⊢
    by_cases hx : word x ∈ S
    · rcases hor x with hx1 | hx1
      · have hne : q (word x) ≠ p (word x) := fun e => (hpq _).1 e.symm
        simp [hx, ← hx1, wq, hne]
      · have hne : x ≠ p (word x) := fun e => (hpq _).1 (e.symm.trans hx1)
        simp [hx, hne, wp]
        exact hx1.symm
    · simp [hx]
  let ρ : Equiv.Perm (Fin (2*m)) := Function.Involutive.toPerm r hinv
  have hρ : ∀ i, ρ i = r i := fun i => rfl
  let U := S.image p
  have hA : ∀ x, x ∈ U.image (fun i => (Equiv.refl (Fin (2*m))) i) ↔
      word x ∈ S ∧ x = p (word x) := by
    intro x
    simp only [Equiv.refl_apply, Finset.image_id', U, Finset.mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩; simp [wp, ha]
    · rintro ⟨h1, h2⟩; exact ⟨word x, h1, h2.symm⟩
  have hB : ∀ x, x ∈ U.image (fun i => ρ i) ↔ word x ∈ S ∧ x = q (word x) := by
    intro x
    simp only [hρ, U, Finset.mem_image]
    constructor
    · rintro ⟨y, ⟨a, ha, rfl⟩, rfl⟩
      simp [r, wp, ha, wq]
    · rintro ⟨h1, h2⟩
      refine ⟨p (word x), ⟨word x, h1, rfl⟩, ?_⟩
      simp [r, wp, h1]
      exact h2.symm
  obtain ⟨a, ha⟩ := hS
  have hne : U.image (fun i => (Equiv.refl (Fin (2*m))) i) ≠ U.image (fun i => ρ i) := by
    intro e
    have h1 : p a ∈ U.image (fun i => (Equiv.refl (Fin (2*m))) i) := (hA _).mpr (by simp [wp, ha])
    rw [e, hB] at h1
    rw [wp] at h1
    exact (hpq a).1 h1.2
  have := hW U (Equiv.refl _) ρ (fun i => rfl) (fun i => wr i) hne
  refine le_trans this (Finset.card_le_card ?_)
  intro j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  intro hj
  have hdis : Disjoint (U.image (fun i => (Equiv.refl (Fin (2*m))) i) ∩ P j)
      (U.image (fun i => ρ i) ∩ P j) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    rw [Finset.mem_inter, hA] at h1
    rw [Finset.mem_inter, hB] at h2
    exact (hpq _).1 (h1.1.2.symm.trans h2.1.2)
  have hun : (U.image (fun i => (Equiv.refl (Fin (2*m))) i) ∩ P j) ∪
      (U.image (fun i => ρ i) ∩ P j) = (P j).filter (fun x => word x ∈ S) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, hA, hB, Finset.mem_filter]
    constructor
    · rintro (⟨⟨h1, _⟩, h3⟩ | ⟨⟨h1, _⟩, h3⟩) <;> exact ⟨h3, h1⟩
    · rintro ⟨h3, h1⟩
      rcases hor x with h | h
      · exact Or.inl ⟨⟨h1, h⟩, h3⟩
      · exact Or.inr ⟨⟨h1, h⟩, h3⟩
  have := Finset.card_union_of_disjoint hdis
  rw [hun] at this
  omega

theorem sum_of {m h : ℕ} (word : Fin (2*m) → Fin m) (P : Fin h → Finset (Fin (2*m)))
    (cut : ∀ S : Finset (Fin m), S.Nonempty → 2 ≤ (Finset.univ.filter (fun j =>
      ((P j).filter (fun x => word x ∈ S)).card % 2 = 1)).card) :
    2 * m ≤ ∑ j, (P j).card := by
  have e1 : ∀ j, (P j).card = ∑ a : Fin m, ((P j).filter (fun x => word x = a)).card := by
    intro j
    exact Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (word x))
  simp only [e1]
  rw [Finset.sum_comm]
  refine le_trans (le_of_eq (show 2 * m = ∑ a : Fin m, 2 by simp [mul_comm])) ?_
  apply Finset.sum_le_sum
  intro a _
  have hc := cut {a} (by simp)
  simp only [Finset.mem_singleton] at hc
  refine le_trans hc ?_
  rw [Finset.card_filter]
  apply Finset.sum_le_sum
  intro j _
  split_ifs with hh
  · omega
  · omega

theorem fits_of {m h : ℕ} (word : Fin (2*m) → Fin m) (P : Fin h → Finset (Fin (2*m)))
    (hP : ∀ j, (P j).card ≤ 1 ∨ ∃ x y : Fin (2*m), y.val = (x.val+1) % (2*m) ∧ P j = {x,y})
    (cut : ∀ S : Finset (Fin m), S.Nonempty → 2 ≤ (Finset.univ.filter (fun j =>
      ((P j).filter (fun x => word x ∈ S)).card % 2 = 1)).card) :
    ∃ σ : Equiv.Perm (Fin m), m + min 1 m + (Finset.univ.filter (fun i : Fin m => ∃ j : Fin m,
      j.val = i.val+1 ∧ ¬ tch word (σ i) (σ j))).card ≤ h := by
  obtain ⟨L, h1, h2, h3⟩ := claim_all word P hP cut Finset.univ
  have hall : ∀ a, a ∈ L := fun a => (h2 a).mpr (Finset.mem_univ a)
  let e := List.Nodup.getEquivOfForallMemList L h1 hall
  have hlen : L.length = m := by simpa using Fintype.card_congr e
  refine ⟨(finCongr hlen).symm.trans e, ?_⟩
  have hb := brk_count' (tch word) L m hlen
  have hinc : (inc word P Finset.univ).card ≤ h := by
    simpa using Finset.card_le_univ (inc word P Finset.univ)
  simp only [Finset.card_univ, Fintype.card_fin] at h3
  have hm : (if (Finset.univ : Finset (Fin m)).Nonempty then 1 else 0) = min 1 m := by
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm; simp
    · have : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      simp [this]; omega
  have : (Finset.univ.filter (fun i : Fin m => ∃ j : Fin m,
      j.val = i.val+1 ∧ ¬ tch word (((finCongr hlen).symm.trans e) i)
        (((finCongr hlen).symm.trans e) j))).card = brk (tch word) L := by
    rw [← hb]
    rfl
  omega

theorem rotv (m : ℕ) (i : Fin m) :
    ((finRotate m i) : ℕ) = if i.val + 1 = m then 0 else i.val + 1 := by
  cases m with
  | zero => exact i.elim0
  | succ n =>
    rw [coe_finRotate]
    simp [Fin.ext_iff, Fin.last]

theorem filt_card {m : ℕ} (word : Fin (2*m) → Fin m) (p q : Fin m → Fin (2*m))
    (hpq : ∀ a, p a ≠ q a ∧ Finset.univ.filter (fun x => word x = a) = {p a, q a})
    (X : Finset (Fin (2*m))) (a : Fin m) :
    (X.filter (fun y => word y = a)).card =
      (if p a ∈ X then 1 else 0) + (if q a ∈ X then 1 else 0) := by
  have e : X.filter (fun y => word y = a) = ({p a, q a} : Finset (Fin (2*m))).filter (· ∈ X) := by
    ext y
    have : y ∈ ({p a, q a} : Finset (Fin (2*m))) ↔ word y = a := by
      rw [← (hpq a).2]; simp
    simp only [Finset.mem_filter, this]
    tauto
  rw [e]
  have hne := (hpq a).1
  by_cases h1 : p a ∈ X <;> by_cases h2 : q a ∈ X <;>
    simp [Finset.filter_insert, Finset.filter_singleton, h1, h2, hne]

theorem xor_same {m : ℕ} (word : Fin (2*m) → Fin m) (p q : Fin m → Fin (2*m))
    (hpq : ∀ a, p a ≠ q a ∧ Finset.univ.filter (fun x => word x = a) = {p a, q a})
    (U : Finset (Fin (2*m))) (π ρ : Equiv.Perm (Fin (2*m)))
    (gπ : ∀ i, word (π i) = word i) (gρ : ∀ i, word (ρ i) = word i) (x : Fin (2*m)) :
    (¬ (x ∈ U.image (fun i => π i) ↔ x ∈ U.image (fun i => ρ i))) ↔
    (¬ (p (word x) ∈ U.image (fun i => π i) ↔ p (word x) ∈ U.image (fun i => ρ i))) := by
  have himg : ∀ (τ : Equiv.Perm (Fin (2*m))), (∀ i, word (τ i) = word i) → ∀ a,
      ((U.image (fun i => τ i)).filter (fun y => word y = a)).card =
        (U.filter (fun y => word y = a)).card := by
    intro τ gτ a
    have : (U.image (fun i => τ i)).filter (fun y => word y = a) =
        (U.filter (fun y => word y = a)).image (fun i => τ i) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨u, hu, rfl⟩, h2⟩
        exact ⟨u, ⟨hu, by rw [← gτ u]; exact h2⟩, rfl⟩
      · rintro ⟨u, ⟨hu, h2⟩, rfl⟩
        exact ⟨⟨u, hu, rfl⟩, by rw [gτ u]; exact h2⟩
    rw [this, Finset.card_image_of_injective _ τ.injective]
  have e1 := himg π gπ (word x)
  have e2 := himg ρ gρ (word x)
  rw [filt_card word p q hpq] at e1 e2
  have hx : x = p (word x) ∨ x = q (word x) := by
    have : x ∈ Finset.univ.filter (fun y => word y = word x) := by simp
    rw [(hpq (word x)).2] at this
    simpa using this
  rcases hx with hx | hx
  · rw [← hx]
  · rw [← hx] at e1 e2
    clear hx himg
    by_cases h1 : x ∈ U.image (fun i => π i) <;> by_cases h2 : x ∈ U.image (fun i => ρ i) <;>
    by_cases h3 : p (word x) ∈ U.image (fun i => π i) <;>
    by_cases h4 : p (word x) ∈ U.image (fun i => ρ i) <;>
    simp [h1, h2, h3, h4] at e1 e2 ⊢ <;> omega

theorem constr {m h : ℕ} (word : Fin (2*m) → Fin m)
    (hw : ∀ a, (Finset.univ.filter (fun x => word x = a)).card = 2)
    (σ : Equiv.Perm (Fin m))
    (hfit : m + min 1 m + (Finset.univ.filter (fun i : Fin m => ∃ j : Fin m,
      j.val = i.val+1 ∧ ¬ tch word (σ i) (σ j))).card ≤ h) :
    ∃ P : Fin h → Finset (Fin (2*m)),
      ((∀ j, (P j).card ≤ 1 ∨ ∃ x y : Fin (2*m), y.val = (x.val+1) % (2*m) ∧ P j = {x,y}) ∧
      (∀ (U : Finset (Fin (2*m))) (π ρ : Equiv.Perm (Fin (2*m))),
        (∀ i, word (π i) = word i) → (∀ i, word (ρ i) = word i) →
        U.image (fun i => π i) ≠ U.image (fun i => ρ i) →
        2 ≤ (Finset.univ.filter (fun j => ((U.image (fun i => π i)) ∩ P j).card % 2 ≠
          ((U.image (fun i => ρ i)) ∩ P j).card % 2)).card)) ∧
      ∑ j, (P j).card = 2 * m := by
  have hpq : ∀ a, ∃ x y, x ≠ y ∧ Finset.univ.filter (fun x => word x = a) = {x, y} :=
    fun a => Finset.card_eq_two.mp (hw a)
  choose p q hpq using hpq
  have hpq' : ∀ a, p a ≠ q a ∧ Finset.univ.filter (fun x => word x = a) = {p a, q a} := hpq
  have wp : ∀ a, word (p a) = a := by
    intro a
    have : p a ∈ Finset.univ.filter (fun x => word x = a) := by rw [(hpq a).2]; simp
    simpa using this
  let link : Fin m → Prop := fun i => ∃ j : Fin m, j.val = i.val + 1 ∧ tch word (σ i) (σ j)
  let start : Fin m → Prop := fun i => ∀ k : Fin m, k.val + 1 = i.val → ¬ tch word (σ k) (σ i)
  have hE : ∀ i : Fin m, ∃ x y : Fin (2*m), link i → (y.val = (x.val+1) % (2*m) ∧
      ((word x = σ i ∧ word y = σ (finRotate m i)) ∨ (word x = σ (finRotate m i) ∧ word y = σ i))) := by
    intro i
    by_cases hl : link i
    · obtain ⟨j, hj, x, y, hf, hxy⟩ := hl
      have : finRotate m i = j := by
        apply Fin.ext; rw [rotv]; have := j.isLt; split_ifs <;> omega
      subst this
      exact ⟨x, y, fun _ => ⟨hf, hxy⟩⟩
    · exact ⟨p (σ i), p (σ i), fun h => absurd h hl⟩
  choose ex ey hexy using hE
  have rotlink : ∀ i, start (finRotate m i) ↔ ¬ link i := by
    intro i
    constructor
    · rintro hs ⟨j, hj, ht⟩
      have : finRotate m i = j := by
        apply Fin.ext; rw [rotv]; have := j.isLt; split_ifs <;> omega
      subst this
      exact hs i hj.symm ht
    · intro hl k hk ht
      have hr := rotv m i
      by_cases hc : i.val + 1 = m
      · rw [if_pos hc] at hr; omega
      · rw [if_neg hc] at hr
        have : k = i := Fin.ext (by omega)
        subst this
        exact hl ⟨finRotate m k, hr, ht⟩
  let R : Fin m → Finset (Fin (2*m)) := fun i => if link i then {ex i, ey i} else {p (σ i)}
  let Z := Fin m ⊕ {i : Fin m // start i}
  let scan : Z → Finset (Fin (2*m)) := Sum.elim R (fun s => {p (σ s.1)})
  have e : Fintype.card {i // start i} = (Finset.univ.filter start).card := by
    rw [Fintype.card_subtype]
  have hcardZ : Fintype.card Z ≤ h := by
    rw [Fintype.card_sum, Fintype.card_fin]
    rw [e]
    have hst : (Finset.univ.filter start).card ≤ min 1 m + (Finset.univ.filter (fun i : Fin m =>
        ∃ j : Fin m, j.val = i.val+1 ∧ ¬ tch word (σ i) (σ j))).card := by
      rw [Finset.card_filter, ← Equiv.sum_comp (finRotate m)]
      have hl1 : (Finset.univ.filter (fun i : Fin m => i.val + 1 = m)).card ≤ min 1 m := by
        apply le_min
        · apply Finset.card_le_one.mpr
          intro a ha b hb
          simp only [Finset.mem_filter] at ha hb
          exact Fin.ext (by omega)
        · simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin m => i.val + 1 = m))
      refine le_trans ?_ (add_le_add hl1 le_rfl)
      rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      by_cases hs : start (finRotate m i)
      · rw [if_pos hs]
        have hl := (rotlink i).mp hs
        by_cases hc : i.val + 1 = m
        · simp [hc]
        · have hi := i.isLt
          have hb : ∃ j : Fin m, j.val = i.val+1 ∧ ¬ tch word (σ i) (σ j) :=
            ⟨⟨i.val + 1, by omega⟩, rfl, fun ht => hl ⟨_, rfl, ht⟩⟩
          simp [hc, hb]
      · rw [if_neg hs]; exact Nat.zero_le _
    omega
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le (α := Z) (β := Fin h)
    (by rw [Fintype.card_fin]; exact hcardZ)
  let P : Fin h → Finset (Fin (2*m)) := fun j =>
    if hj : ∃ z, ι z = j then scan (Classical.choose hj) else ∅
  have hPι : ∀ z, P (ι z) = scan z := by
    intro z
    have hj : ∃ z', ι z' = ι z := ⟨z, rfl⟩
    simp only [P, dif_pos hj]
    rw [ι.injective (Classical.choose_spec hj)]
  have sumP : ∀ g : Finset (Fin (2*m)) → ℕ, g ∅ = 0 → ∑ j, g (P j) = ∑ z, g (scan z) := by
    intro g hg
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ι))]
    · rw [Finset.sum_map]
      exact Finset.sum_congr rfl (fun z _ => by rw [hPι])
    · intro j _ hj
      have : ¬ ∃ z, ι z = j := by
        rintro ⟨z, rfl⟩; exact hj (Finset.mem_map_of_mem ι (Finset.mem_univ z))
      simp only [P, dif_neg this, hg]
  have exy_ne : ∀ i, link i → ex i ≠ ey i := by
    intro i hl e
    obtain ⟨_, hxy⟩ := hexy i hl
    have hne : σ i ≠ σ (finRotate m i) := by
      intro e2
      have := σ.injective e2
      obtain ⟨j, hj, _⟩ := hl
      have h3 := congrArg Fin.val this
      rw [rotv] at h3
      split_ifs at h3 <;> omega
    rw [e] at hxy
    rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hne (h1.symm.trans h2)
    · exact hne (h2.symm.trans h1)
  refine ⟨P, ⟨?_, ?_⟩, ?_⟩
  · intro j
    by_cases hj : ∃ z, ι z = j
    · obtain ⟨z, rfl⟩ := hj
      rw [hPι]
      rcases z with i | s
      · simp only [scan, Sum.elim_inl, R]
        split_ifs with hl
        · exact Or.inr ⟨ex i, ey i, (hexy i hl).1, rfl⟩
        · left; simp
      · left; simp [scan]
    · left; simp [P, dif_neg hj]
  · intro U π ρ gπ gρ hAB
    let D : Finset (Fin m) := Finset.univ.filter (fun a =>
      ¬ (p a ∈ U.image (fun i => π i) ↔ p a ∈ U.image (fun i => ρ i)))
    have hd : ∀ x, ¬ (x ∈ U.image (fun i => π i) ↔ x ∈ U.image (fun i => ρ i)) ↔ word x ∈ D := by
      intro x
      rw [xor_same word p q hpq' U π ρ gπ gρ x]
      simp [D]
    have key : ∀ Q : Finset (Fin (2*m)), ((U.image (fun i => π i) ∩ Q).card % 2 ≠
        (U.image (fun i => ρ i) ∩ Q).card % 2) ↔
        (Q.filter (fun x => word x ∈ D)).card % 2 = 1 := by
      intro Q
      have c1 : (U.image (fun i => π i) ∩ Q).card =
          ∑ x ∈ Q, if x ∈ U.image (fun i => π i) then 1 else 0 := by
        rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
      have c2 : (U.image (fun i => ρ i) ∩ Q).card =
          ∑ x ∈ Q, if x ∈ U.image (fun i => ρ i) then 1 else 0 := by
        rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
      have c3 : (Q.filter (fun x => word x ∈ D)).card = ∑ x ∈ Q, if word x ∈ D then 1 else 0 :=
        Finset.card_filter _ _
      have c4 : ∑ x ∈ Q, ((if x ∈ U.image (fun i => π i) then 1 else 0) +
          (if x ∈ U.image (fun i => ρ i) then 1 else 0)) =
          ∑ x ∈ Q, (2 * (if x ∈ U.image (fun i => π i) ∧ x ∈ U.image (fun i => ρ i) then 1 else 0)
            + (if word x ∈ D then 1 else 0)) := by
        apply Finset.sum_congr rfl
        intro x _
        have hdx := hd x
        by_cases h1 : x ∈ U.image (fun i => π i) <;> by_cases h2 : x ∈ U.image (fun i => ρ i) <;>
          by_cases h3 : word x ∈ D <;> simp [h1, h2, h3] at hdx ⊢
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at c4
      omega
    let c : Finset (Fin (2*m)) → ℕ := fun Q => (Q.filter (fun x => word x ∈ D)).card
    have hfilt : (Finset.univ.filter (fun j => (U.image (fun i => π i) ∩ P j).card % 2 ≠
        (U.image (fun i => ρ i) ∩ P j).card % 2)) =
        Finset.univ.filter (fun j => c (P j) % 2 = 1) :=
      Finset.filter_congr (fun j _ => key (P j))
    rw [hfilt]
    let t : Fin m → ℕ := fun i => if σ i ∈ D then 1 else 0
    have tle : ∀ i, t i ≤ 1 := by intro i; simp only [t]; split_ifs <;> omega
    have ct_inl : ∀ i, c (scan (Sum.inl i)) = t i + (if link i then t (finRotate m i) else 0) := by
      intro i
      simp only [c, scan, Sum.elim_inl, R, t]
      by_cases hl : link i
      · simp only [if_pos hl]
        obtain ⟨_, hxy⟩ := hexy i hl
        have hne := exy_ne i hl
        rw [Finset.filter_insert, Finset.filter_singleton]
        generalize finRotate m i = j at hxy ⊢
        rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          by_cases d1 : σ i ∈ D <;> by_cases d2 : σ j ∈ D <;>
          simp [h1, h2, d1, d2, hne]
      · simp only [if_neg hl]
        by_cases d1 : σ i ∈ D <;> simp [Finset.filter_singleton, wp, d1]
    have ct_inr : ∀ s : {i // start i}, c (scan (Sum.inr s)) = t s.1 := by
      intro s
      simp only [c, scan, Sum.elim_inr, t]
      by_cases d1 : σ s.1 ∈ D <;> simp [Finset.filter_singleton, wp, d1]
    have hex : ∃ j, c (P j) % 2 = 1 := by
      by_contra hno
      push Not at hno
      have hz : ∀ z, c (scan z) % 2 = 0 := by
        intro z; have := hno (ι z); rw [hPι] at this; omega
      have ht0 : ∀ n, ∀ i : Fin m, i.val = n → t i = 0 := by
        intro n
        induction n with
        | zero =>
          intro i hi
          have hs : start i := by intro k hk; omega
          have := hz (Sum.inr ⟨i, hs⟩)
          rw [ct_inr] at this
          change t i % 2 = 0 at this
          have := tle i
          omega
        | succ n ihn =>
          intro i hi
          have hk : n < m := by have := i.isLt; omega
          have tk := ihn ⟨n, hk⟩ rfl
          have hrot : finRotate m ⟨n, hk⟩ = i := by
            apply Fin.ext; rw [rotv]; have := i.isLt; simp only at *; split_ifs <;> omega
          by_cases hl : link ⟨n, hk⟩
          · have := hz (Sum.inl ⟨n, hk⟩)
            rw [ct_inl, if_pos hl, hrot, tk] at this
            have := tle i
            omega
          · have hs : start i := by rw [← hrot]; exact (rotlink _).mpr hl
            have := hz (Sum.inr ⟨i, hs⟩)
            rw [ct_inr] at this
            change t i % 2 = 0 at this
            have := tle i
            omega
      obtain ⟨x, hx⟩ : ∃ x, ¬ (x ∈ U.image (fun i => π i) ↔ x ∈ U.image (fun i => ρ i)) := by
        by_contra hh
        push Not at hh
        exact hAB (Finset.ext hh)
      have hD := (hd x).mp hx
      have := ht0 _ (σ.symm (word x)) rfl
      simp [t, hD] at this
    have heven : (Finset.univ.filter (fun j => c (P j) % 2 = 1)).card % 2 = 0 := by
      have s1 : (Finset.univ.filter (fun j => c (P j) % 2 = 1)).card = ∑ j, c (P j) % 2 := by
        rw [Finset.card_filter]
        apply Finset.sum_congr rfl
        intro j _
        split_ifs with hh <;> omega
      rw [s1, ← Finset.sum_nat_mod, sumP c (by simp [c]), Fintype.sum_sum_type]
      simp only [ct_inl, ct_inr]
      rw [Finset.sum_add_distrib]
      have s2 : ∑ s : {i // start i}, t s.1 = ∑ i, if start i then t i else 0 := by
        rw [← (Finset.sum_subtype (p := start) (Finset.univ.filter start)
          (fun x => by rw [Finset.mem_filter]; simp) t), Finset.sum_filter]
      have s3 : (∑ i, if start i then t i else 0) =
          ∑ i, if link i then 0 else t (finRotate m i) := by
        rw [← Equiv.sum_comp (finRotate m)]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hl : link i
        · rw [if_neg (fun hs => (rotlink i).mp hs hl), if_pos hl]
        · rw [if_pos ((rotlink i).mpr hl), if_neg hl]
      have s4 : ∑ i, t (finRotate m i) = ∑ i, t i := Equiv.sum_comp _ t
      have s5 : ∑ i, (if link i then t (finRotate m i) else 0) +
          ∑ i, (if link i then 0 else t (finRotate m i)) = ∑ i, t (finRotate m i) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        split_ifs <;> simp
      rw [s2, s3]
      omega
    have hpos : 0 < (Finset.univ.filter (fun j => c (P j) % 2 = 1)).card := by
      obtain ⟨j, hj⟩ := hex
      exact Finset.card_pos.mpr ⟨j, by simp [hj]⟩
    omega
  · rw [sumP Finset.card Finset.card_empty, Fintype.sum_sum_type]
    have e1 : ∀ i, (R i).card = if link i then 2 else 1 := by
      intro i
      simp only [R]
      split_ifs with hl
      · exact Finset.card_pair (exy_ne i hl)
      · simp
    have e2 : ∀ i, (if start (finRotate m i) then 1 else 0) = if link i then 0 else 1 := by
      intro i
      by_cases hl : link i
      · rw [if_neg (fun hs => (rotlink i).mp hs hl), if_pos hl]
      · rw [if_pos ((rotlink i).mpr hl), if_neg hl]
    have e4 : (Finset.univ.filter start).card = ∑ i, if link i then 0 else 1 := by
      rw [Finset.card_filter, ← Equiv.sum_comp (finRotate m)]
      exact Finset.sum_congr rfl (fun i _ => e2 i)
    have h5 : ∑ s : {i // start i}, (scan (Sum.inr s)).card = (Finset.univ.filter start).card := by
      rw [← e]; simp [scan]
    have h6 : ∑ i : Fin m, (scan (Sum.inl i)).card = ∑ i, if link i then 2 else 1 :=
      Finset.sum_congr rfl (fun i _ => e1 i)
    have e3 : ∀ i, ((if link i then 2 else 1) + if link i then 0 else 1) = 2 := by
      intro i; split_ifs <;> rfl
    rw [h5, h6, e4, ← Finset.sum_add_distrib, Finset.sum_congr rfl (fun i _ => e3 i)]
    simp [mul_comm]

theorem main_std (m h : ℕ) (word : Fin (2*m) → Fin m)
    (hw : ∀ a, (Finset.univ.filter (fun x => word x = a)).card = 2) :
    (∀ P : Fin h → Finset (Fin (2*m)),
      ((∀ j, (P j).card ≤ 1 ∨ ∃ x y : Fin (2*m), y.val = (x.val+1) % (2*m) ∧ P j = {x,y}) ∧
       ∀ (U : Finset (Fin (2*m))) (π ρ : Equiv.Perm (Fin (2*m))),
        (∀ i, word (π i) = word i) → (∀ i, word (ρ i) = word i) →
        U.image (fun i => π i) ≠ U.image (fun i => ρ i) →
        2 ≤ (Finset.univ.filter (fun j => ((U.image (fun i => π i)) ∩ P j).card % 2 ≠
          ((U.image (fun i => ρ i)) ∩ P j).card % 2)).card) →
      (∃ σ : Equiv.Perm (Fin m), m + min 1 m + (Finset.univ.filter (fun i : Fin m =>
        ∃ j : Fin m, j.val = i.val+1 ∧ ¬ tch word (σ i) (σ j))).card ≤ h) ∧
      2*m ≤ ∑ j, (P j).card) ∧
    ((∃ σ : Equiv.Perm (Fin m), m + min 1 m + (Finset.univ.filter (fun i : Fin m =>
        ∃ j : Fin m, j.val = i.val+1 ∧ ¬ tch word (σ i) (σ j))).card ≤ h) →
      ∃ P : Fin h → Finset (Fin (2*m)),
      ((∀ j, (P j).card ≤ 1 ∨ ∃ x y : Fin (2*m), y.val = (x.val+1) % (2*m) ∧ P j = {x,y}) ∧
       ∀ (U : Finset (Fin (2*m))) (π ρ : Equiv.Perm (Fin (2*m))),
        (∀ i, word (π i) = word i) → (∀ i, word (ρ i) = word i) →
        U.image (fun i => π i) ≠ U.image (fun i => ρ i) →
        2 ≤ (Finset.univ.filter (fun j => ((U.image (fun i => π i)) ∩ P j).card % 2 ≠
          ((U.image (fun i => ρ i)) ∩ P j).card % 2)).card) ∧
      ∑ j, (P j).card = 2*m) := by
  constructor
  · rintro P ⟨hP, hW⟩
    have cut := cut_of word P hw hW
    exact ⟨fits_of word P hP cut, sum_of word P cut⟩
  · rintro ⟨σ, hσ⟩
    exact constr word hw σ hσ

end PEqualNP.Outside.L_lib_1920

theorem PEqualNP.Outside.L_lib_1920 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ (m h : Nat) (word : Fin (2*m) → Fin m),
  (∀ a, (Finset.univ.filter (fun x => word x = a)).card = 2) →
  let Col := Finset (Fin (2*m))
  let follows := fun x y : Fin (2*m) => y.val = (x.val+1) % (2*m)
  let touch := fun a b : Fin m => ∃ x y, follows x y ∧
    ((word x = a ∧ word y = b) ∨ (word x = b ∧ word y = a))
  let fits := ∃ σ : Equiv.Perm (Fin m), m + min 1 m +
    (Finset.univ.filter (fun i : Fin m => ∃ j : Fin m,
      j.val = i.val+1 ∧ ¬ touch (σ i) (σ j))).card ≤ h
  let good := fun π : Equiv.Perm (Fin (2*m)) => ∀ i, word (π i) = word i
  let works := fun P : Fin h → Col =>
    (∀ j, (P j).card ≤ 1 ∨ ∃ x y, follows x y ∧ P j = {x,y}) ∧
    ∀ (U : Col) (π ρ : Equiv.Perm (Fin (2*m))), good π → good ρ →
      let A := U.image (fun i => π i)
      let B := U.image (fun i => ρ i)
      A ≠ B → 2 ≤ (Finset.univ.filter (fun j =>
        (A ∩ P j).card % 2 ≠ (B ∩ P j).card % 2)).card
  (∀ P, works P → fits ∧ 2*m ≤ ∑ j, (P j).card) ∧
  (fits → ∃ P, works P ∧ (∑ j, (P j).card) = 2*m)) := by
  intro m h word hw
  dsimp only
  convert PEqualNP.Outside.L_lib_1920.main_std m h word (by convert hw) <;> exact Iff.rfl

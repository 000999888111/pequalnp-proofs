import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1787

open Finset

theorem mp {n : ℕ} {σ : Equiv.Perm (Fin n)} (hT : ∀ x y : Fin n, ∃ j : ℕ, (σ^[j]) x = y)
    (x : Fin n) : Function.minimalPeriod σ x = n := by
  have hpos : 0 < Function.minimalPeriod σ x := by
    apply Function.IsPeriodicPt.minimalPeriod_pos (orderOf_pos σ)
    show (σ^[orderOf σ]) x = x
    rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]; rfl
  apply le_antisymm
  · have := Finset.card_le_card_of_injOn (fun k => (σ^[k]) x)
      (s := range (Function.minimalPeriod σ x)) (t := univ) (by simp) (by
        intro a ha b hb h
        exact Function.iterate_injOn_Iio_minimalPeriod (by simpa using ha) (by simpa using hb) h)
    simpa using this
  · have : (univ : Finset (Fin n)) ⊆
        (range (Function.minimalPeriod σ x)).image (fun k => (σ^[k]) x) := by
      intro y _
      obtain ⟨j, rfl⟩ := hT x y
      simp only [mem_image, mem_range]
      exact ⟨j % _, Nat.mod_lt _ hpos, Function.iterate_mod_minimalPeriod_eq⟩
    have := (card_le_card this).trans card_image_le
    simpa using this

theorem ite' {n : ℕ} {σ : Equiv.Perm (Fin n)} (hT : ∀ x y : Fin n, ∃ j : ℕ, (σ^[j]) x = y)
    (x : Fin n) (a b : ℕ) : (σ^[a]) x = (σ^[b]) x ↔ a % n = b % n := by
  have h := mp hT x
  constructor
  · intro e
    have npos : 0 < n := Fin.pos x
    rw [← Function.iterate_mod_minimalPeriod_eq (n := a),
      ← Function.iterate_mod_minimalPeriod_eq (n := b), h] at e
    exact Function.iterate_injOn_Iio_minimalPeriod (by rw [h]; exact Nat.mod_lt _ npos)
      (by rw [h]; exact Nat.mod_lt _ npos) e
  · intro e
    rw [← Function.iterate_mod_minimalPeriod_eq (n := a),
      ← Function.iterate_mod_minimalPeriod_eq (n := b), h, e]

theorem per {n : ℕ} {σ : Equiv.Perm (Fin n)} (hT : ∀ x y : Fin n, ∃ j : ℕ, (σ^[j]) x = y)
    (x : Fin n) : (σ^[n]) x = x := by
  have := (ite' hT x n 0).2 (by simp)
  simpa using this

theorem red {n : ℕ} {σ : Equiv.Perm (Fin n)} (hT : ∀ x y : Fin n, ∃ j : ℕ, (σ^[j]) x = y)
    (x : Fin n) (a c m : ℕ) (h : a = c + m * n) : (σ^[a]) x = (σ^[c]) x := by
  subst h
  induction m with
  | zero => simp
  | succ m ih => rw [show c + (m+1) * n = n + (c + m * n) by ring, Function.iterate_add_apply,
      per hT, ih]

theorem rep {n : ℕ} {σ : Equiv.Perm (Fin n)} (hT : ∀ x y : Fin n, ∃ j : ℕ, (σ^[j]) x = y)
    (x y : Fin n) : ∃ k < n, (σ^[k]) x = y := by
  obtain ⟨j, rfl⟩ := hT x y
  exact ⟨j % n, Nat.mod_lt _ (Fin.pos x), (ite' hT x _ _).2 (Nat.mod_mod _ _)⟩

theorem sy {n : ℕ} {σ : Equiv.Perm (Fin n)} (hT : ∀ x y : Fin n, ∃ j : ℕ, (σ^[j]) x = y)
    (z : Fin n) : σ.symm z = (σ^[n-1]) z := by
  apply σ.injective
  have npos : 0 < n := Fin.pos z
  rw [Equiv.apply_symm_apply, ← Function.iterate_succ_apply' (f := σ),
    Nat.succ_eq_add_one, Nat.sub_add_cancel npos, per hT]

theorem cm {n : ℕ} (σ : Equiv.Perm (Fin n)) (a b : ℕ) (z : Fin n) :
    (σ^[a]) ((σ^[b]) z) = (σ^[b]) ((σ^[a]) z) := by
  rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply]

theorem z2 (a b : ZMod 2) : a = b ↔ a + b = 0 := by revert a b; decide

def uu {n : ℕ} (U : Finset (Fin n)) (z : Fin n) : ZMod 2 := if z ∈ U then 1 else 0

def bb {n : ℕ} (σ : Equiv.Perm (Fin n)) (U : Finset (Fin n)) (z : Fin n) : ZMod 2 :=
  uu U z + uu U (σ.symm z)

theorem pl {n : ℕ} {inst : DecidableEq (Fin n)} (σ : Equiv.Perm (Fin n)) (U C : Finset (Fin n)) :
    (U ∩ C).card % 2 = ((U.image (fun i => σ i)) ∩ C).card % 2 ↔ ∑ z ∈ C, bb σ U z = 0 := by
  rw [← ZMod.natCast_eq_natCast_iff', z2]
  have h1 : ((U ∩ C).card : ZMod 2) = ∑ z ∈ C, uu U z := by
    simp only [uu]
    simp
    congr 2; ext; simp [and_comm]
  have h2 : ((U.image (fun i => σ i) ∩ C).card : ZMod 2) = ∑ z ∈ C, uu U (σ.symm z) := by
    have : U.image (fun i => σ i) ∩ C = C.filter (fun z => σ.symm z ∈ U) := by
      ext z; simp only [mem_inter, mem_image, mem_filter]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, hc⟩; exact ⟨hc, by simpa using ha⟩
      · rintro ⟨hc, ha⟩; exact ⟨⟨_, ha, by simp⟩, hc⟩
    rw [this, Finset.natCast_card_filter]
    refine Finset.sum_congr rfl (fun z _ => ?_); unfold uu; congr
  rw [h1, h2, ← Finset.sum_add_distrib]
  rfl

theorem tel {n : ℕ} (σ : Equiv.Perm (Fin n)) (U : Finset (Fin n)) (z : Fin n) (m : ℕ) :
    ∑ k ∈ range m, bb σ U ((σ^[k+1]) z) = uu U ((σ^[m]) z) + uu U z := by
  induction m with
  | zero =>
    simp only [range_zero, sum_empty, Function.iterate_zero, id]
    generalize uu U z = a; revert a; decide
  | succ m ih =>
    rw [sum_range_succ, ih, bb, Function.iterate_succ_apply', Equiv.symm_apply_apply]
    generalize uu U ((σ^[m]) z) = a
    generalize uu U z = b
    generalize uu U (σ ((σ^[m]) z)) = c
    revert a b c; decide

theorem sh {n : ℕ} {σ : Equiv.Perm (Fin n)} (hT : ∀ x y : Fin n, ∃ j : ℕ, (σ^[j]) x = y)
    (U : Finset (Fin n)) (hU : 2 * U.card < n) (m : ℕ)
    (hb : ∀ z, bb σ U ((σ^[m]) z) = bb σ U z) (z : Fin n) : uu U ((σ^[m]) z) = uu U z := by
  have hw : ∀ z, uu U (σ z) + uu U ((σ^[m]) (σ z)) = uu U z + uu U ((σ^[m]) z) := by
    intro z
    have h := hb (σ z)
    have hs : (σ^[m]) (σ z) = σ ((σ^[m]) z) := by
      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
    rw [hs] at h ⊢
    simp only [bb, Equiv.symm_apply_apply] at h
    revert h
    generalize uu U (σ z) = a
    generalize uu U (σ ((σ^[m]) z)) = b
    generalize uu U z = c
    generalize uu U ((σ^[m]) z) = d
    revert a b c d; decide
  have hk : ∀ k y, uu U ((σ^[k]) y) + uu U ((σ^[m]) ((σ^[k]) y)) = uu U y + uu U ((σ^[m]) y) := by
    intro k y
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', hw, ih]
  have hc : ∀ y, uu U y + uu U ((σ^[m]) y) = uu U z + uu U ((σ^[m]) z) := by
    intro y
    obtain ⟨j, rfl⟩ := hT z y
    exact hk j z
  have hinj : Function.Injective (σ^[m]) := σ.injective.iterate m
  by_contra hne
  have h1 : ∀ y, y ∉ U → (σ^[m]) y ∈ U := by
    intro y hy
    have := hc y
    have e : uu U z + uu U ((σ^[m]) z) = 1 := by
      revert hne
      generalize uu U z = a
      generalize uu U ((σ^[m]) z) = b
      revert a b; decide
    rw [e] at this
    unfold uu at this
    by_contra h2
    simp [hy, h2] at this
  have := Finset.card_le_card_of_injOn (σ^[m]) (s := univ \ U) (t := U)
    (by intro y hy; exact h1 y (by simpa using hy)) hinj.injOn
  rw [card_sdiff, card_univ, Fintype.card_fin, inter_univ] at this
  omega

theorem ps {n : ℕ} {σ : Equiv.Perm (Fin n)} (hT : ∀ x y : Fin n, ∃ j : ℕ, (σ^[j]) x = y)
    (x : Fin n) {a b : ℕ} (ha : a < n) (hb : b < n) (h : (σ^[a]) x = (σ^[b]) x) : a = b := by
  rw [ite' hT] at h; rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h

theorem z01 (a b : ZMod 2) (h : a ≠ 0 ↔ b ≠ 0) : a = b := by revert a b; decide

theorem z1 (a : ZMod 2) (h : a ≠ 0) : a = 1 := by revert a; decide

theorem mainR {n : ℕ} {σ : Equiv.Perm (Fin n)} (hT : ∀ x y : Fin n, ∃ j : ℕ, (σ^[j]) x = y)
    (hn : 3 ≤ n) {α : Type} [DecidableEq α] (lab : Fin n → α)
    (c1 : ∀ x y, lab x = lab y → x = y ∨ (n % 2 = 0 ∧ (σ^[n/2]) x = y))
    (c2 : ∀ x y, lab x = lab ((σ^[n/2]) x) → lab y = lab ((σ^[n/2]) y) → lab x ≠ lab y →
        n % 4 = 0 ∧ ((σ^[n/4]) x = y ∨ (σ^[n/4]) y = x))
    (U : Finset (Fin n)) (hU : 2 * U.card < n)
    (hs : ∀ z, ∑ w ∈ univ.filter (fun w => lab w = lab z), bb σ U w = 0) :
    ∀ z, bb σ U z = 0 := by
  have hH0 : ∀ z, (σ^[n/2]) z ≠ z := by
    intro z h
    have := ps hT z (a := n/2) (b := 0) (by omega) (by omega) (by simpa using h)
    omega
  have s1 : ∀ z, lab z ≠ lab ((σ^[n/2]) z) → bb σ U z = 0 := by
    intro z hz
    have h := hs z
    rwa [Finset.sum_eq_single z] at h
    · intro w hw hwz
      rcases c1 z w (mem_filter.1 hw).2.symm with h1 | ⟨_, h1⟩
      · exact absurd h1.symm hwz
      · subst h1; exact absurd (mem_filter.1 hw).2.symm hz
    · intro h; simp at h
  by_cases hev : n % 2 = 0
  swap
  · intro z
    apply s1
    intro h
    rcases c1 _ _ h with h1 | ⟨h1, _⟩
    · exact hH0 z h1.symm
    · exact hev h1
  have hHH : ∀ z, (σ^[n/2]) ((σ^[n/2]) z) = z := by
    intro z
    rw [← Function.iterate_add_apply, red hT z (n/2 + n/2) 0 1 (by omega)]; rfl
  have s2 : ∀ z, bb σ U ((σ^[n/2]) z) = bb σ U z := by
    intro z
    by_cases hz : lab z = lab ((σ^[n/2]) z)
    · have h := hs z
      have e : univ.filter (fun w => lab w = lab z) = {z, (σ^[n/2]) z} := by
        ext w
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
        constructor
        · intro hw
          rcases c1 z w hw.symm with h1 | ⟨_, h1⟩
          · exact Or.inl h1.symm
          · exact Or.inr h1.symm
        · rintro (rfl | rfl)
          · rfl
          · exact hz.symm
      rw [e, sum_pair (hH0 z).symm] at h
      exact ((z2 _ _).2 h).symm
    · rw [s1 z hz, s1]
      rw [hHH]; exact fun h => hz h.symm
  have s3 := sh hT U hU (n/2) s2
  by_contra hne
  push Not at hne
  obtain ⟨z0, hz0⟩ := hne
  have hp0 : lab z0 = lab ((σ^[n/2]) z0) := by
    by_contra h; exact hz0 (s1 z0 h)
  have supp : ∀ y, bb σ U y ≠ 0 → y = z0 ∨ y = (σ^[n/2]) z0 ∨
      (n % 4 = 0 ∧ (y = (σ^[n/4]) z0 ∨ (σ^[n/4]) y = z0)) := by
    intro y hy
    have py : lab y = lab ((σ^[n/2]) y) := by
      by_contra h; exact hy (s1 y h)
    by_cases h : lab z0 = lab y
    · rcases c1 z0 y h with h1 | ⟨_, h1⟩
      · exact Or.inl h1.symm
      · exact Or.inr (Or.inl h1.symm)
    · obtain ⟨h4, h5⟩ := c2 z0 y hp0 py h
      exact Or.inr (Or.inr ⟨h4, h5.imp Eq.symm id⟩)
  have ta : ∀ k, k < n/2 → bb σ U ((σ^[k+1]) z0) ≠ 0 →
      k + 1 = n/2 ∨ (n % 4 = 0 ∧ k + 1 = n/4) := by
    intro k hk hb
    rcases supp _ hb with h | h | ⟨h4, h | h⟩
    · have := ps hT z0 (a := k+1) (b := 0) (by omega) (by omega) h; omega
    · exact Or.inl (ps hT z0 (by omega) (by omega) h)
    · exact Or.inr ⟨h4, ps hT z0 (by omega) (by omega) h⟩
    · rw [← Function.iterate_add_apply] at h
      have := ps hT z0 (a := n/4 + (k+1)) (b := 0) (by omega) (by omega) h; omega
  have t1 := tel σ U z0 (n/2)
  rw [s3, (z2 _ _).1 rfl] at t1
  have b0 := z1 _ hz0
  by_cases h4 : n % 4 = 0
  swap
  · rw [sum_eq_single (n/2 - 1), Nat.sub_add_cancel (by omega), s2, b0] at t1
    · exact one_ne_zero t1
    · intro k hk hk2
      by_contra hb
      rcases ta k (by simpa using hk) hb with h | ⟨h, _⟩ <;> omega
    · intro h; simp at h; omega
  rw [sum_eq_add (n/4 - 1) (n/2 - 1) (by omega), Nat.sub_add_cancel (by omega),
    Nat.sub_add_cancel (by omega), s2, b0] at t1
  rotate_left
  · intro k hk hk2
    by_contra hb
    rcases ta k (by simpa using hk) hb with h | ⟨_, h⟩ <;> omega
  · intro h; simp at h; omega
  · intro h; simp at h; omega
  have bq : bb σ U ((σ^[n/4]) z0) = 1 := by
    revert t1; generalize bb σ U ((σ^[n/4]) z0) = a; revert a; decide
  have qq : ∀ z, (σ^[n/4]) ((σ^[n/4]) z) = (σ^[n/2]) z := by
    intro z; rw [← Function.iterate_add_apply]; congr 1; omega
  have qinj : Function.Injective (σ^[n/4]) := σ.injective.iterate _
  have s4 : ∀ z, bb σ U ((σ^[n/4]) z) = bb σ U z := by
    intro z
    apply z01
    constructor
    · intro h
      rcases supp _ h with h1 | h1 | ⟨_, h1 | h1⟩
      · have : z = (σ^[n/2]) ((σ^[n/4]) z0) := qinj (by rw [h1, cm σ (n/4) (n/2), qq, hHH])
        rw [this, s2, bq]; exact one_ne_zero
      · have : z = (σ^[n/4]) z0 := qinj (by rw [h1, qq])
        rw [this, bq]; exact one_ne_zero
      · rw [qinj h1]; exact hz0
      · rw [qq] at h1; rw [← hHH z, h1, s2, b0]; exact one_ne_zero
    · intro h
      rcases supp _ h with h1 | h1 | ⟨_, h1 | h1⟩
      · rw [h1, bq]; exact one_ne_zero
      · rw [h1, cm σ (n/4) (n/2), s2, bq]; exact one_ne_zero
      · rw [h1, qq, s2, b0]; exact one_ne_zero
      · rw [h1, b0]; exact one_ne_zero
  have s5 := sh hT U hU (n/4) s4
  have t2 := tel σ U z0 (n/4)
  rw [s5, (z2 _ _).1 rfl] at t2
  rw [sum_eq_single (n/4 - 1), Nat.sub_add_cancel (by omega), bq] at t2
  · exact one_ne_zero t2
  · intro k hk hk2
    by_contra hb
    have hk' := mem_range.1 hk
    rcases ta k (by omega) hb with h | ⟨_, h⟩ <;> omega
  · intro h; simp at h; omega

theorem arp {n : ℕ} {σ : Equiv.Perm (Fin n)} (hT : ∀ x y : Fin n, ∃ j : ℕ, (σ^[j]) x = y)
    (x : Fin n) (p : ℕ → Prop) [DecidablePred p] (D : Finset ℕ)
    (hb : ∀ k < n, ((if p k then 1 else 0 : ZMod 2) +
      (if p (if k = 0 then n - 1 else k - 1) then 1 else 0)) = if k ∈ D then 1 else 0)
    (k : ℕ) (hk : k < n) :
    bb σ (((range n).filter p).image (fun k => (σ^[k]) x)) ((σ^[k]) x) = if k ∈ D then 1 else 0 := by
  have mem : ∀ a < n, (σ^[a]) x ∈ ((range n).filter p).image (fun k => (σ^[k]) x) ↔ p a := by
    intro a ha
    simp only [mem_image, mem_filter, mem_range]
    constructor
    · rintro ⟨b, ⟨hb, hp⟩, e⟩
      rwa [ps hT x hb ha e] at hp
    · intro h; exact ⟨a, ⟨ha, h⟩, rfl⟩
  have hs : σ.symm ((σ^[k]) x) = (σ^[if k = 0 then n - 1 else k - 1]) x := by
    rcases k with _ | j
    · simp [sy hT]
    · simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
      rw [Function.iterate_succ_apply', Equiv.symm_apply_apply]
  rw [← hb k hk, bb, hs, uu, uu, if_congr (mem k hk) rfl rfl, if_congr (mem _ (by split_ifs <;> omega)) rfl rfl]

theorem ar {n : ℕ} {σ : Equiv.Perm (Fin n)} (hT : ∀ x y : Fin n, ∃ j : ℕ, (σ^[j]) x = y)
    (x : Fin n) (p : ℕ → Prop) [DecidablePred p] (D : Finset ℕ) (hD : D ⊆ range n)
    (hb : ∀ k < n, ((if p k then 1 else 0 : ZMod 2) +
      (if p (if k = 0 then n - 1 else k - 1) then 1 else 0)) = if k ∈ D then 1 else 0)
    (C : Finset (Fin n)) :
    ∑ z ∈ C, bb σ (((range n).filter p).image (fun k => (σ^[k]) x)) z =
      ∑ k ∈ D, if (σ^[k]) x ∈ C then 1 else 0 := by
  have pw : ∀ z, bb σ (((range n).filter p).image (fun k => (σ^[k]) x)) z =
      ∑ k ∈ D, if (σ^[k]) x = z then 1 else 0 := by
    intro z
    obtain ⟨k, hk, rfl⟩ := rep hT x z
    rw [arp hT x p D hb k hk]
    rw [sum_congr rfl (g := fun i => if i = k then 1 else 0), sum_ite_eq']
    intro i hi
    have hi' := mem_range.1 (hD hi)
    by_cases e : i = k
    · simp [e]
    · rw [if_neg e, if_neg]; intro h; exact e (ps hT x hi' hk h)
  rw [sum_congr rfl (fun z _ => pw z), sum_comm]
  exact sum_congr rfl (fun k _ => sum_ite_eq _ _ _)

theorem l1 {n : ℕ} {σ : Equiv.Perm (Fin n)} (hT : ∀ x y : Fin n, ∃ j : ℕ, (σ^[j]) x = y)
    {ι : Type} (P : ι → Finset (Fin n))
    (HW : ∀ U : Finset (Fin n), 2 * U.card < n → (∀ j, ∑ z ∈ P j, bb σ U z = 0) →
      ∀ z, bb σ U z = 0)
    (x : Fin n) (d : ℕ) (hd0 : 0 < d) (hdn : d < n) (hl : ∀ j, x ∈ P j ↔ (σ^[d]) x ∈ P j) :
    n ≤ 2 * d := by
  have hb : ∀ k < n, ((if (k < d) then 1 else 0 : ZMod 2) +
      (if ((if k = 0 then n - 1 else k - 1) < d) then 1 else 0)) =
      if k ∈ ({0, d} : Finset ℕ) then 1 else 0 := by
    intro k hk
    simp only [mem_insert, mem_singleton]
    split_ifs <;> first | decide | (exfalso; omega)
  have hD : ({0, d} : Finset ℕ) ⊆ range n := by
    intro k hk; simp at hk; simp; omega
  by_contra hlt
  have hc : ((range n).filter (· < d)).image (fun k => (σ^[k]) x) = (range d).image (fun k => (σ^[k]) x) := by
    congr 1; ext k; simp; omega
  have hcard : 2 * (((range n).filter (· < d)).image (fun k => (σ^[k]) x)).card < n := by
    rw [hc]; have := card_image_le (s := range d) (f := fun k => (σ^[k]) x); simp at this; omega
  have h := HW _ hcard (by
    intro j
    rw [ar hT x _ _ hD hb, sum_pair (by omega)]
    simp only [Function.iterate_zero, id, hl j]
    generalize (if (σ^[d]) x ∈ P j then (1 : ZMod 2) else 0) = a; revert a; decide) x
  have := arp hT x _ _ hb 0 (by omega)
  simp only [Function.iterate_zero, id] at this
  rw [this] at h
  simp at h

theorem l2 {n : ℕ} {σ : Equiv.Perm (Fin n)} (hT : ∀ x y : Fin n, ∃ j : ℕ, (σ^[j]) x = y)
    {ι : Type} (P : ι → Finset (Fin n))
    (HW : ∀ U : Finset (Fin n), 2 * U.card < n → (∀ j, ∑ z ∈ P j, bb σ U z = 0) →
      ∀ z, bb σ U z = 0)
    (x : Fin n) (t : ℕ) (ht0 : 0 < t) (htn : t < n / 2) (hev : n % 2 = 0)
    (hl1 : ∀ j, x ∈ P j ↔ (σ^[n/2]) x ∈ P j)
    (hl2 : ∀ j, (σ^[t]) x ∈ P j ↔ (σ^[n/2 + t]) x ∈ P j) :
    n ≤ 4 * t := by
  have hb : ∀ k < n, ((if (k < t ∨ (n/2 ≤ k ∧ k < n/2 + t)) then 1 else 0 : ZMod 2) +
      (if (let m := (if k = 0 then n - 1 else k - 1); m < t ∨ (n/2 ≤ m ∧ m < n/2 + t))
        then 1 else 0)) =
      if k ∈ ({0, t, n/2, n/2 + t} : Finset ℕ) then 1 else 0 := by
    intro k hk
    simp only [mem_insert, mem_singleton]
    split_ifs <;> first | decide | (exfalso; omega)
  have hD : ({0, t, n/2, n/2 + t} : Finset ℕ) ⊆ range n := by
    intro k hk; simp at hk; simp; omega
  by_contra hlt
  have hcard : 2 * (((range n).filter (fun k => k < t ∨ (n/2 ≤ k ∧ k < n/2 + t))).image
      (fun k => (σ^[k]) x)).card < n := by
    have h1 := card_image_le (s := (range n).filter (fun k => k < t ∨ (n/2 ≤ k ∧ k < n/2 + t)))
      (f := fun k => (σ^[k]) x)
    have h2 : (range n).filter (fun k => k < t ∨ (n/2 ≤ k ∧ k < n/2 + t)) ⊆
        range t ∪ Ico (n/2) (n/2 + t) := by
      intro k; simp <;> omega
    have h3 := (card_le_card h2).trans (card_union_le _ _)
    simp at h3
    omega
  have h := HW _ hcard (by
    intro j
    rw [ar hT x _ _ hD hb, sum_insert (by simp; omega), sum_insert (by simp; omega),
      sum_insert (by simp; omega), sum_singleton]
    simp only [Function.iterate_zero, id, hl1 j, hl2 j]
    generalize (if (σ^[n/2]) x ∈ P j then (1 : ZMod 2) else 0) = a
    generalize (if (σ^[n/2 + t]) x ∈ P j then (1 : ZMod 2) else 0) = b
    revert a b; decide) x
  have := arp hT x _ _ hb 0 (by omega)
  simp only [Function.iterate_zero, id] at this
  rw [this] at h
  simp at h

theorem zi (p q : Prop) [Decidable p] [Decidable q] :
    ((if p then 1 else 0 : ZMod 2) + (if q then 1 else 0) = 0) ↔ (p ↔ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq] <;> decide

theorem mimg {n : ℕ} {inst : DecidableEq (Fin n)} (σ : Equiv.Perm (Fin n)) (U : Finset (Fin n))
    (z : Fin n) : z ∈ U.image (fun i => σ i) ↔ σ.symm z ∈ U := by
  simp only [mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩; simpa using ha
  · intro h; exact ⟨_, h, by simp⟩

theorem bz {n : ℕ} {inst : DecidableEq (Fin n)} (σ : Equiv.Perm (Fin n)) (U : Finset (Fin n)) :
    (∀ z, bb σ U z = 0) ↔ U.image (fun i => σ i) = U := by
  constructor
  · intro h; ext z; rw [mimg]
    have e := h z
    unfold bb uu at e
    by_cases h1 : z ∈ U <;> by_cases h2 : σ.symm z ∈ U <;> simp [h1, h2] at e ⊢ <;> revert e <;> decide
  · intro h z
    have e : z ∈ U ↔ σ.symm z ∈ U := by rw [← mimg σ U z, h]
    unfold bb uu
    by_cases h1 : z ∈ U
    · rw [if_pos h1, if_pos (e.1 h1)]; decide
    · rw [if_neg h1, if_neg (fun h2 => h1 (e.2 h2))]; decide

theorem hh0 {n : ℕ} {σ : Equiv.Perm (Fin n)} (hT : ∀ x y : Fin n, ∃ j : ℕ, (σ^[j]) x = y)
    (hn : 3 ≤ n) (z : Fin n) : (σ^[n/2]) z ≠ z := by
  intro h
  have := ps hT z (a := n/2) (b := 0) (by omega) (by omega) (by simpa using h)
  omega

theorem good {n : ℕ} {σ : Equiv.Perm (Fin n)} (hT : ∀ x y : Fin n, ∃ j : ℕ, (σ^[j]) x = y)
    (hn : 3 ≤ n) (π : Equiv.Perm (Fin n)) (hπ : ∀ i, π i = i ∨ π i = σ i) : π = 1 ∨ π = σ := by
  by_cases hc : ∃ i, π i = σ i
  · right
    obtain ⟨i, hi⟩ := hc
    have step : ∀ y, π y = σ y → π (σ y) = σ (σ y) := by
      intro y hy
      rcases hπ (σ y) with h1 | h1
      · exfalso
        have : σ y = y := π.injective (by rw [h1, hy])
        exact hh0 hT hn y (by
          have e : ∀ k, (σ^[k]) y = y := by
            intro k; induction k with
            | zero => rfl
            | succ k ih => rw [Function.iterate_succ_apply', ih, this]
          exact e _)
      · exact h1
    have hk : ∀ k, π ((σ^[k]) i) = σ ((σ^[k]) i) := by
      intro k; induction k with
      | zero => exact hi
      | succ k ih => rw [Function.iterate_succ_apply']; exact step _ ih
    ext y
    obtain ⟨k, rfl⟩ := hT i y
    rw [hk k]
  · left
    push Not at hc
    ext y
    rcases hπ y with h1 | h1
    · simp [h1]
    · exact absurd h1 (hc y)

theorem hwiff : letI : ∀ p : Prop, Decidable p := Classical.propDecidable
    ∀ (n h : Nat) (σ : Equiv.Perm (Fin n)), 3 ≤ n → (∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y) →
    ∀ P : Fin h → Finset (Fin n),
    ((∀ (U : Finset (Fin n)) (π ρ : Equiv.Perm (Fin n)), 2 * U.card < n →
      (∀ i, π i = i ∨ π i = σ i) → (∀ i, ρ i = i ∨ ρ i = σ i) →
      let S := U.image (fun i => π i)
      let T := U.image (fun i => ρ i)
      (∀ j, (S ∩ P j).card % 2 = (T ∩ P j).card % 2) → S = T) ↔
      (∀ U : Finset (Fin n), 2 * U.card < n → (∀ j, ∑ z ∈ P j, bb σ U z = 0) →
        ∀ z, bb σ U z = 0)) := by
  intro n h σ hn hT P
  constructor
  · intro W U hU hj
    have h1 := W U 1 σ hU (fun i => Or.inl rfl) (fun i => Or.inr rfl)
    simp only [Equiv.Perm.coe_one, id_eq, Finset.image_id'] at h1
    exact (bz σ U).2 (h1 (fun j => (pl σ U (P j)).2 (hj j))).symm
  · intro W U π ρ hU hπ hρ
    rcases good hT hn π hπ with e1 | e1 <;> rcases good hT hn ρ hρ with e2 | e2
    · rw [e1, e2]; intro S T _; rfl
    · rw [e1, e2]; intro S T hj
      simp only [S, T, Equiv.Perm.coe_one, id_eq, Finset.image_id'] at hj ⊢
      exact ((bz σ U).1 (W U hU (fun j => (pl σ U (P j)).1 (hj j)))).symm
    · rw [e1, e2]; intro S T hj
      simp only [S, T, Equiv.Perm.coe_one, id_eq, Finset.image_id'] at hj ⊢
      exact (bz σ U).1 (W U hU (fun j => (pl σ U (P j)).1 (hj j).symm))
    · rw [e1, e2]; intro S T _; rfl

theorem part1 : letI : ∀ p : Prop, Decidable p := Classical.propDecidable
    ∀ (n h : Nat) (σ : Equiv.Perm (Fin n)), 3 ≤ n → (∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y) →
    ∀ P : Fin h → Finset (Fin n), (∀ i j, i ≠ j → Disjoint (P i) (P j)) →
    let label := fun x : Fin n => Finset.univ.filter (fun j : Fin h => x ∈ P j)
    ((∀ (U : Finset (Fin n)) (π ρ : Equiv.Perm (Fin n)), 2 * U.card < n →
      (∀ i, π i = i ∨ π i = σ i) → (∀ i, ρ i = i ∨ ρ i = σ i) →
      let S := U.image (fun i => π i)
      let T := U.image (fun i => ρ i)
      (∀ j, (S ∩ P j).card % 2 = (T ∩ P j).card % 2) → S = T) ↔
      (∀ x y, label x = label y → x = y ∨ (n % 2 = 0 ∧ (σ^[n/2]) x = y)) ∧
      (∀ x y, label x = label ((σ^[n/2]) x) → label y = label ((σ^[n/2]) y) →
        label x ≠ label y → n % 4 = 0 ∧ ((σ^[n/4]) x = y ∨ (σ^[n/4]) y = x))) := by
  intro n h σ hn hT P hdisj label
  have hlab : ∀ x y, label x = label y ↔ ∀ j, x ∈ P j ↔ y ∈ P j := by
    intro x y
    constructor
    · intro e j
      have := congrArg (fun s => j ∈ s) e
      simpa [label] using this
    · intro e; ext j; simp [label, e j]
  refine (hwiff n h σ hn hT P).trans ?_
  constructor
  · intro W
    have c1 : ∀ x y, label x = label y → x = y ∨ (n % 2 = 0 ∧ (σ^[n/2]) x = y) := by
      intro x y e
      by_cases hxy : x = y
      · exact Or.inl hxy
      right
      obtain ⟨d, hd, rfl⟩ := rep hT x y
      have hd0 : d ≠ 0 := by rintro rfl; exact hxy rfl
      have a1 := l1 hT P W x d (by omega) hd ((hlab _ _).1 e)
      have hb : (σ^[n - d]) ((σ^[d]) x) = x := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hd.le, per hT]
      have a2 := l1 hT P W ((σ^[d]) x) (n - d) (by omega) (by omega) (by
        intro j; rw [hb]; exact ((hlab _ _).1 e j).symm)
      refine ⟨by omega, ?_⟩
      congr 1; omega
    refine ⟨c1, ?_⟩
    intro x y hx hy hne
    have hev : n % 2 = 0 := by
      rcases c1 _ _ hx with h1 | ⟨h1, _⟩
      · exact absurd h1.symm (hh0 hT hn x)
      · exact h1
    have core : ∀ a s, 0 < s → s < n/2 → label a = label ((σ^[n/2]) a) →
        label ((σ^[s]) a) = label ((σ^[n/2]) ((σ^[s]) a)) → 4 * s = n := by
      intro a s hs0 hs ha hb
      have e1 := l2 hT P W a s hs0 hs hev ((hlab _ _).1 ha) (by
        rw [Function.iterate_add_apply]; exact (hlab _ _).1 hb)
      have r1 : (σ^[n/2 - s]) ((σ^[s]) a) = (σ^[n/2]) a := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
      have r2 : (σ^[n/2 + (n/2 - s)]) ((σ^[s]) a) = a := by
        rw [← Function.iterate_add_apply, red hT a _ 0 1 (by omega)]; rfl
      have e2 := l2 hT P W ((σ^[s]) a) (n/2 - s) (by omega) (by omega) hev
        ((hlab _ _).1 hb) (by rw [r1, r2]; exact fun j => ((hlab _ _).1 ha j).symm)
      omega
    obtain ⟨t, ht, rfl⟩ := rep hT x y
    have ht0 : t ≠ 0 := by rintro rfl; exact hne rfl
    have ht2 : t ≠ n/2 := by rintro rfl; exact hne hx
    by_cases hlt : t < n/2
    · have := core x t (by omega) hlt hx hy
      exact ⟨by omega, Or.inl (by congr 1; omega)⟩
    · have hb : (σ^[n - t]) ((σ^[t]) x) = x := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel ht.le, per hT]
      have := core ((σ^[t]) x) (n - t) (by omega) (by omega) hy (by rw [hb]; exact hx)
      refine ⟨by omega, Or.inr ?_⟩
      rw [show n/4 = n - t by omega]; exact hb
  · rintro ⟨c1, c2⟩ U hU hj
    apply mainR hT hn label c1 c2 U hU
    intro z
    by_cases hz : ∃ j, z ∈ P j
    · obtain ⟨j, hj'⟩ := hz
      have e : univ.filter (fun w => label w = label z) = P j := by
        ext w
        simp only [mem_filter, mem_univ, true_and, hlab]
        constructor
        · intro hw; exact (hw j).2 hj'
        · intro hw k
          by_cases hk : k = j
          · subst hk; exact ⟨fun _ => hj', fun _ => hw⟩
          · exact ⟨fun h1 => absurd hw (Finset.disjoint_left.1 (hdisj k j hk) h1),
              fun h1 => absurd hj' (Finset.disjoint_left.1 (hdisj k j hk) h1)⟩
      rw [e]; exact hj j
    · push Not at hz
      have tot : ∑ w, bb σ U w = 0 := by
        unfold bb
        rw [sum_add_distrib, Equiv.sum_comp σ.symm (uu U)]
        generalize ∑ w, uu U w = a; revert a; decide
      have e : univ.filter (fun w => ¬ label w = label z) = univ.biUnion P := by
        ext w
        simp only [mem_filter, mem_univ, true_and, hlab, mem_biUnion]
        constructor
        · intro hw; push Not at hw
          obtain ⟨k, hk⟩ := hw
          rcases hk with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact ⟨k, h1⟩
          · exact absurd h2 (hz k)
        · rintro ⟨k, hk⟩ hw; exact hz k ((hw k).1 hk)
      have hbu : ∑ w ∈ univ.biUnion P, bb σ U w = 0 := by
        rw [sum_biUnion (by intro i _ j _ hij; exact hdisj i j hij)]
        exact sum_eq_zero (fun j _ => hj j)
      rw [← sum_filter_add_sum_filter_not univ (fun w => label w = label z), e,
        hbu, add_zero] at tot
      exact tot

theorem hHH {n : ℕ} {σ : Equiv.Perm (Fin n)} (hT : ∀ x y : Fin n, ∃ j : ℕ, (σ^[j]) x = y)
    (hev : n % 2 = 0) (z : Fin n) : (σ^[n/2]) ((σ^[n/2]) z) = z := by
  rw [← Function.iterate_add_apply, red hT z (n/2 + n/2) 0 1 (by omega)]; rfl

theorem hq {n : ℕ} {σ : Equiv.Perm (Fin n)} (hT : ∀ x y : Fin n, ∃ j : ℕ, (σ^[j]) x = y)
    (h4 : n % 4 = 0) (u v : Fin n) (h : (σ^[n/4]) u = v ∨ (σ^[n/4]) v = u) :
    v = (σ^[n/4]) u ∨ v = (σ^[3 * (n/4)]) u := by
  rcases h with h | h
  · exact Or.inl h.symm
  · right
    rw [← h, ← Function.iterate_add_apply, red hT v _ 0 1 (by omega)]; rfl

theorem lb {n : ℕ} {σ : Equiv.Perm (Fin n)} (hT : ∀ x y : Fin n, ∃ j : ℕ, (σ^[j]) x = y)
    (hn : 3 ≤ n) {α : Type} [DecidableEq α] (lab : Fin n → α)
    (c1 : ∀ x y, lab x = lab y → x = y ∨ (n % 2 = 0 ∧ (σ^[n/2]) x = y))
    (c2 : ∀ x y, lab x = lab ((σ^[n/2]) x) → lab y = lab ((σ^[n/2]) y) → lab x ≠ lab y →
        n % 4 = 0 ∧ ((σ^[n/4]) x = y ∨ (σ^[n/4]) y = x)) :
    n ≤ (univ.image lab).card + (if n % 2 = 1 then 0 else if n % 4 = 0 then 2 else 1) := by
  have key : ∀ E : Finset (Fin n), E.card ≤ (if n % 2 = 1 then 0 else if n % 4 = 0 then 2 else 1) →
      Set.InjOn lab ↑(univ \ E) →
      n ≤ (univ.image lab).card + (if n % 2 = 1 then 0 else if n % 4 = 0 then 2 else 1) := by
    intro E hE hinj
    have h1 := card_le_card_of_injOn lab (s := univ \ E) (t := univ.image lab)
      (by intro z _; simp) hinj
    have h2 : (univ \ E).card + E.card = n := by
      rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
      have : E.card ≤ n := by simpa using card_le_univ E
      omega
    omega
  by_cases hA : ∃ x, lab x = lab ((σ^[n/2]) x)
  swap
  · push Not at hA
    apply key ∅ (by simp)
    intro z _ w _ e
    rcases c1 z w e with h1 | ⟨_, h1⟩
    · exact h1
    · subst h1; exact absurd e (hA z)
  obtain ⟨x, hx⟩ := hA
  have hev : n % 2 = 0 := by
    rcases c1 _ _ hx with h1 | ⟨h1, _⟩
    · exact absurd h1.symm (hh0 hT hn x)
    · exact h1
  have fromx : ∀ a z w, lab a = lab ((σ^[n/2]) a) → z ≠ a → w ≠ a → z ≠ w → lab z = lab w →
      lab z ≠ lab a := by
    intro a z w ha hza hwa hzw e ez
    rcases c1 z w e with h1 | ⟨_, h1⟩
    · exact hzw h1
    rcases c1 a z ez.symm with h2 | ⟨_, h2⟩
    · exact hza h2.symm
    · subst h2; subst h1; exact hwa (hHH hT hev a)
  have pairz : ∀ z w, z ≠ w → lab z = lab w → lab z = lab ((σ^[n/2]) z) := by
    intro z w hzw e
    rcases c1 z w e with h1 | ⟨_, h1⟩
    · exact absurd h1 hzw
    · rw [h1]; exact e
  by_cases hB : ∃ y, lab y = lab ((σ^[n/2]) y) ∧ lab y ≠ lab x
  · obtain ⟨y, hy, hyx⟩ := hB
    have h4 := (c2 x y hx hy hyx.symm).1
    apply key {x, y} (by rw [if_neg (by omega), if_pos h4]; exact card_le_two)
    intro z hz w hw e
    by_contra hzw
    simp only [coe_sdiff, coe_univ, coe_insert, coe_singleton, Set.mem_diff, Set.mem_univ,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_and, not_or] at hz hw
    have n1 := fromx x z w hx hz.1 hw.1 hzw e
    have n2 := fromx y z w hy hz.2 hw.2 hzw e
    have pz := pairz z w hzw e
    have r1 := hq hT h4 x y (c2 x y hx hy hyx.symm).2
    have r2 := hq hT h4 y z (c2 y z hy pz (fun h => n2 h.symm)).2
    apply n1
    have : z = x ∨ z = (σ^[n/2]) x := by
      rcases r1 with r1 | r1 <;> rcases r2 with r2 | r2 <;> rw [r2, r1, ← Function.iterate_add_apply]
      · right; congr 1; omega
      · left; rw [red hT x _ 0 1 (by omega)]; rfl
      · left; rw [red hT x _ 0 1 (by omega)]; rfl
      · right; rw [red hT x _ (n/2) 1 (by omega)]
    rcases this with h | h <;> rw [h]
    exact hx.symm
  · push Not at hB
    apply key {x} (by rw [if_neg (by omega)]; split_ifs <;> simp)
    intro z hz w hw e
    by_contra hzw
    simp only [coe_sdiff, coe_univ, coe_singleton, Set.mem_diff, Set.mem_univ,
      Set.mem_singleton_iff, true_and] at hz hw
    exact fromx x z w hx hz hw hzw e (hB z (pairz z w hzw e))

theorem imb {n h : ℕ} (lab : Fin n → Finset (Fin h)) (hl : ∀ x, lab x = ∅ ∨ ∃ j, lab x = {j}) :
    (univ.image lab).card ≤ h + 1 := by
  have : univ.image lab ⊆ insert ∅ (univ.image (fun j : Fin h => ({j} : Finset (Fin h)))) := by
    intro s hs
    obtain ⟨x, _, rfl⟩ := mem_image.1 hs
    rcases hl x with e | ⟨j, e⟩
    · rw [e]; exact mem_insert_self _ _
    · rw [e]; exact mem_insert_of_mem (mem_image.2 ⟨j, mem_univ _, rfl⟩)
  have := (card_le_card this).trans (card_insert_le _ _)
  have h2 := card_image_le (s := (univ : Finset (Fin h))) (f := fun j : Fin h => ({j} : Finset (Fin h)))
  simp only [card_univ, Fintype.card_fin] at h2
  omega

theorem cst {n h : ℕ} {σ : Equiv.Perm (Fin n)} (P : Fin h → Finset (Fin n))
    (hdisj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (c1 : ∀ x y, (∀ j, x ∈ P j ↔ y ∈ P j) → x = y ∨ (n % 2 = 0 ∧ (σ^[n/2]) x = y)) :
    n ≤ (∑ j, (P j).card) + (if n % 2 = 1 then 1 else 2) := by
  rw [← card_biUnion (by intro i _ j _ hij; exact hdisj i j hij)]
  set C0 := univ.filter (fun x => ∀ j, x ∉ P j)
  have h1 : (univ : Finset (Fin n)) ⊆ univ.biUnion P ∪ C0 := by
    intro x _
    by_cases hx : ∃ j, x ∈ P j
    · obtain ⟨j, hj⟩ := hx; exact mem_union_left _ (mem_biUnion.2 ⟨j, mem_univ _, hj⟩)
    · push Not at hx; exact mem_union_right _ (by simp [C0, hx])
  have h2 : C0.card ≤ (if n % 2 = 1 then 1 else 2) := by
    by_cases hc : C0.Nonempty
    · obtain ⟨x0, hx0⟩ := hc
      have sub : C0 ⊆ {x0, (σ^[n/2]) x0} := by
        intro w hw
        simp only [C0, mem_filter, mem_univ, true_and] at hx0 hw
        rcases c1 x0 w (fun j => ⟨fun h => absurd h (hx0 j), fun h => absurd h (hw j)⟩) with
          e | ⟨_, e⟩
        · rw [e]; exact mem_insert_self _ _
        · rw [← e]; exact mem_insert_of_mem (mem_singleton_self _)
      split_ifs with hodd
      · have sub' : C0 ⊆ {x0} := by
          intro w hw
          simp only [C0, mem_filter, mem_univ, true_and] at hx0 hw
          rcases c1 x0 w (fun j => ⟨fun h => absurd h (hx0 j), fun h => absurd h (hw j)⟩) with
            e | ⟨e, _⟩
          · rw [e]; exact mem_singleton_self _
          · omega
        simpa using card_le_card sub'
      · exact (card_le_card sub).trans card_le_two
    · rw [not_nonempty_iff_eq_empty.1 hc]; simp
  have := (card_le_card h1).trans (card_union_le _ _)
  simp only [card_univ, Fintype.card_fin] at this
  omega

def gg (n k : ℕ) : ℕ :=
  if n % 2 = 1 then k else if n % 4 = 0 then
    (if k = n/2 then 0 else if k = 3 * (n/4) then n/4 else if k < n/2 then k
      else if k < 3 * (n/4) then k - 1 else k - 2)
  else (if k = n/2 then 0 else if k < n/2 then k else k - 1)

theorem gE (n a b : ℕ) (hn : 3 ≤ n) (ha : a < n) (hb : b < n) (e : gg n a = gg n b) :
    a = b ∨ (n % 2 = 0 ∧ (a + n/2 = b ∨ b + n/2 = a)) := by
  unfold gg at e; split_ifs at e <;> omega

theorem gpair (n a b : ℕ) (hn : 3 ≤ n) (ha : a < n) (hb : b < n) (hab : a ≠ b)
    (e : gg n a = gg n b) : n % 2 = 0 ∧ ((gg n a = 0 ∧ (a = 0 ∨ a = n/2)) ∨
      (n % 4 = 0 ∧ gg n a = n/4 ∧ (a = n/4 ∨ a = 3 * (n/4)))) := by
  unfold gg at e ⊢; split_ifs at e ⊢ <;> omega

theorem gb (n a : ℕ) (hn : 3 ≤ n) (ha : a < n) :
    gg n a ≤ (if n % 2 = 1 then n - 1 else n - (if n % 4 = 0 then 3 else 2)) := by
  unfold gg; split_ifs <;> omega

theorem g0 (n : ℕ) : gg n 0 = 0 := by unfold gg; split_ifs <;> omega

theorem g2 (n : ℕ) (hn : 3 ≤ n) (hev : n % 2 = 0) : gg n (n/2) = 0 := by
  unfold gg; split_ifs <;> omega

theorem cons {n h budget : ℕ} {σ : Equiv.Perm (Fin n)}
    (hT : ∀ x y : Fin n, ∃ j : ℕ, (σ^[j]) x = y) (hn : 3 ≤ n)
    (hgh : ∀ a < n, gg n a ≤ h) (hbud : n - (if n % 2 = 1 then 1 else 2) ≤ budget) :
    ∃ P : Fin h → Finset (Fin n), (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
      (∀ x y, (∀ j, x ∈ P j ↔ y ∈ P j) → x = y ∨ (n % 2 = 0 ∧ (σ^[n/2]) x = y)) ∧
      (∀ x y, (∀ j, x ∈ P j ↔ (σ^[n/2]) x ∈ P j) → (∀ j, y ∈ P j ↔ (σ^[n/2]) y ∈ P j) →
        ¬ (∀ j, x ∈ P j ↔ y ∈ P j) → n % 4 = 0 ∧ ((σ^[n/4]) x = y ∨ (σ^[n/4]) y = x)) ∧
      (∑ j, (P j).card) ≤ budget := by
  let x0 : Fin n := ⟨0, by omega⟩
  let P : Fin h → Finset (Fin n) := fun j =>
    ((range n).filter (fun k => gg n k = j.val + 1)).image (fun k => (σ^[k]) x0)
  have memP : ∀ a < n, ∀ j, (σ^[a]) x0 ∈ P j ↔ gg n a = j.val + 1 := by
    intro a ha j
    simp only [P, mem_image, mem_filter, mem_range]
    constructor
    · rintro ⟨b, ⟨hb, hp⟩, e⟩
      rwa [ps hT x0 hb ha e] at hp
    · intro hp; exact ⟨a, ⟨ha, hp⟩, rfl⟩
  have same : ∀ a < n, ∀ b < n, (∀ j, (σ^[a]) x0 ∈ P j ↔ (σ^[b]) x0 ∈ P j) ↔ gg n a = gg n b := by
    intro a ha b hb
    constructor
    · intro hj
      by_contra hne
      by_cases ga : gg n a = 0
      · have := (hj ⟨gg n b - 1, by have := hgh b hb; omega⟩)
        rw [memP a ha, memP b hb] at this
        simp only at this
        omega
      · have := (hj ⟨gg n a - 1, by have := hgh a ha; omega⟩)
        rw [memP a ha, memP b hb] at this
        simp only at this
        omega
    · intro e j; rw [memP a ha, memP b hb, e]
  have hdis : ∀ i j, i ≠ j → Disjoint (P i) (P j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro z hi hj
    obtain ⟨a, ha, rfl⟩ := rep hT x0 z
    rw [memP a ha] at hi hj
    exact hij (Fin.ext (by omega))
  refine ⟨P, hdis, ?_, ?_, ?_⟩
  · intro x y hxy
    obtain ⟨a, ha, rfl⟩ := rep hT x0 x
    obtain ⟨b, hb, rfl⟩ := rep hT x0 y
    rcases gE n a b hn ha hb ((same a ha b hb).1 hxy) with e | ⟨hev, e | e⟩
    · left; rw [e]
    · right; refine ⟨hev, ?_⟩
      rw [← Function.iterate_add_apply]; congr 1; omega
    · right; refine ⟨hev, ?_⟩
      rw [← Function.iterate_add_apply, red hT x0 _ b 1 (by omega)]
  · intro x y hx hy hxy
    obtain ⟨a, ha, rfl⟩ := rep hT x0 x
    obtain ⟨b, hb, rfl⟩ := rep hT x0 y
    obtain ⟨a', ha', ea⟩ := rep hT x0 ((σ^[n/2]) ((σ^[a]) x0))
    obtain ⟨b', hb', eb⟩ := rep hT x0 ((σ^[n/2]) ((σ^[b]) x0))
    have naa : a' ≠ a := by
      rintro rfl; exact hh0 hT hn _ ea.symm
    have nbb : b' ≠ b := by
      rintro rfl; exact hh0 hT hn _ eb.symm
    rw [← ea] at hx
    rw [← eb] at hy
    have pa := gpair n a a' hn ha ha' naa.symm ((same a ha a' ha').1 hx)
    have pb := gpair n b b' hn hb hb' nbb.symm ((same b hb b' hb').1 hy)
    have nab : gg n a ≠ gg n b := fun e => hxy ((same a ha b hb).2 e)
    have hq0 : 0 < n / 4 ∨ n % 4 ≠ 0 := by omega
    have : n % 4 = 0 ∧ (b = n/4 + a ∨ b + n = n/4 + a ∨ a = n/4 + b ∨ a + n = n/4 + b) := by
      omega
    obtain ⟨h4, e | e | e | e⟩ := this
    · exact ⟨h4, Or.inl (by rw [← Function.iterate_add_apply, e])⟩
    · exact ⟨h4, Or.inl (by rw [← Function.iterate_add_apply, red hT x0 _ b 1 (by omega)])⟩
    · exact ⟨h4, Or.inr (by rw [← Function.iterate_add_apply, e])⟩
    · exact ⟨h4, Or.inr (by rw [← Function.iterate_add_apply, red hT x0 _ a 1 (by omega)])⟩
  · rw [← card_biUnion (by intro i _ j _ hij; exact hdis i j hij)]
    have sub : univ.biUnion P ⊆
        (((range n).erase 0).erase (if n % 2 = 1 then 0 else n/2)).image (fun k => (σ^[k]) x0) := by
      intro z hz
      obtain ⟨j, _, hj⟩ := mem_biUnion.1 hz
      obtain ⟨a, ha, rfl⟩ := rep hT x0 z
      rw [memP a ha] at hj
      refine mem_image.2 ⟨a, ?_, rfl⟩
      simp only [mem_erase, mem_range]
      have hj0 : gg n a ≠ 0 := by omega
      refine ⟨?_, ?_, ha⟩
      · split_ifs with hodd
        · intro e; subst e; exact hj0 (g0 n)
        · intro e; subst e; exact hj0 (g2 n hn (by omega))
      · intro e; subst e; exact hj0 (g0 n)
    have := (card_le_card sub).trans card_image_le
    split_ifs at this hbud with hodd
    · rw [Finset.erase_idem, card_erase_of_mem (by simp; omega)] at this
      simp at this
      omega
    · rw [card_erase_of_mem (by simp; omega), card_erase_of_mem (by simp; omega)] at this
      simp at this
      omega

theorem conv : letI : ∀ p : Prop, Decidable p := Classical.propDecidable
    ∀ (n h : Nat) (P : Fin h → Finset (Fin n)) (x y : Fin n),
    Finset.univ.filter (fun j : Fin h => x ∈ P j) = Finset.univ.filter (fun j : Fin h => y ∈ P j) ↔
      ∀ j, x ∈ P j ↔ y ∈ P j := by
  intro n h P x y
  constructor
  · intro e j
    have := congrArg (fun s => j ∈ s) e
    simpa using this
  · intro e; ext j; simp [e j]

theorem lab1 : letI : ∀ p : Prop, Decidable p := Classical.propDecidable
    ∀ (n h : Nat) (P : Fin h → Finset (Fin n)), (∀ i j, i ≠ j → Disjoint (P i) (P j)) →
    ∀ x : Fin n, Finset.univ.filter (fun j : Fin h => x ∈ P j) = ∅ ∨
      ∃ j, Finset.univ.filter (fun j : Fin h => x ∈ P j) = {j} := by
  intro n h P hP x
  by_cases hx : ∃ j, x ∈ P j
  · obtain ⟨j, hj⟩ := hx
    right; refine ⟨j, ?_⟩
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro hk; by_contra hne; exact Finset.disjoint_left.1 (hP k j hne) hk hj
    · rintro rfl; exact hj
  · left
    push Not at hx
    ext k; simp [hx k]

end PEqualNP.Outside.L_lib_1787

theorem PEqualNP.Outside.L_lib_1787 :
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ (n h budget : Nat) (σ : Equiv.Perm (Fin n)), 3 ≤ n →
  (∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y) →
  let Col := Finset (Fin n)
  let good := fun π : Equiv.Perm (Fin n) => ∀ i, π i = i ∨ π i = σ i
  let works := fun (P : Fin h → Col) =>
    ∀ (U : Col) (π ρ : Equiv.Perm (Fin n)), 2 * U.card < n → good π → good ρ →
      let S := U.image (fun i => π i)
      let T := U.image (fun i => ρ i)
      (∀ j, (S ∩ P j).card % 2 = (T ∩ P j).card % 2) → S = T
  let disj := fun (P : Fin h → Col) => ∀ i j, i ≠ j → Disjoint (P i) (P j)
  let half := σ^[n / 2]
  let quarter := σ^[n / 4]
  (∀ P : Fin h → Col, disj P →
    let label := fun x : Fin n => Finset.univ.filter (fun j : Fin h => x ∈ P j)
    works P ↔
      (∀ x y, label x = label y → x = y ∨ (n % 2 = 0 ∧ half x = y)) ∧
      (∀ x y, label x = label (half x) → label y = label (half y) →
        label x ≠ label y → n % 4 = 0 ∧ (quarter x = y ∨ quarter y = x))) ∧
  ((∃ P, disj P ∧ works P ∧ (∑ j, (P j).card) ≤ budget) ↔
    if n % 2 = 1 then n - 1 ≤ h ∧ n - 1 ≤ budget
    else n - (if n % 4 = 0 then 3 else 2) ≤ h ∧ n - 2 ≤ budget) := by
  intro n h budget σ hn hT Col good works disj half quarter
  refine ⟨fun P hP => PEqualNP.Outside.L_lib_1787.part1 n h σ hn hT P hP, ?_⟩
  constructor
  · rintro ⟨P, hP, hw, hc⟩
    obtain ⟨c1, c2⟩ := (PEqualNP.Outside.L_lib_1787.part1 n h σ hn hT P hP).1 hw
    have e1 := PEqualNP.Outside.L_lib_1787.lb hT hn _ c1 c2
    have e2 := PEqualNP.Outside.L_lib_1787.imb _ (PEqualNP.Outside.L_lib_1787.lab1 n h P hP)
    simp only [PEqualNP.Outside.L_lib_1787.conv n h P] at c1
    have e3 := PEqualNP.Outside.L_lib_1787.cst (σ := σ) P hP c1
    split_ifs at e1 e3 ⊢ <;> omega
  · intro hc
    have hgh : ∀ a < n, PEqualNP.Outside.L_lib_1787.gg n a ≤ h := by
      intro a ha
      have := PEqualNP.Outside.L_lib_1787.gb n a hn ha
      split_ifs at hc this <;> omega
    have hbud : n - (if n % 2 = 1 then 1 else 2) ≤ budget := by
      split_ifs at hc ⊢ <;> omega
    obtain ⟨P, hP, c1, c2, hcost⟩ := PEqualNP.Outside.L_lib_1787.cons hT hn hgh hbud
    refine ⟨P, hP, (PEqualNP.Outside.L_lib_1787.part1 n h σ hn hT P hP).2 ⟨?_, ?_⟩, hcost⟩
    · simp only [PEqualNP.Outside.L_lib_1787.conv n h P]; exact c1
    · simp only [ne_eq, PEqualNP.Outside.L_lib_1787.conv n h P]; exact c2

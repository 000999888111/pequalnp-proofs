import PEqualNP.Defs
import Mathlib

namespace PEqualNP.Outside.L_lib_1754_aux

open Finset

/-! ## Parity of a pair against a test, in terms of labels -/

theorem par_iff {α : Type*} [DecidableEq α] (o x y z w : α) :
    (∀ v, v ≠ o → ((if x = v then 1 else 0) + (if z = v then 1 else 0)) % 2 =
        ((if y = v then 1 else 0) + (if w = v then 1 else 0)) % 2) ↔
      ((x = y ∧ z = w) ∨ s(x, y) = s(z, w)) := by
  rw [Sym2.eq_iff]
  constructor
  · intro H
    have hx := H x; have hy := H y; have hz := H z; have hw := H w
    by_cases hxo : x = o <;> by_cases hyo : y = o <;> by_cases hzo : z = o <;>
      by_cases hwo : w = o <;> grind
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) v _
    · omega
    · split_ifs <;> omega
    · omega

/-! ## Facts about the n-cycle -/

theorem fix_free {n : ℕ} (σ : Equiv.Perm (Fin n)) (hn : 2 ≤ n)
    (hcyc : ∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y) (x : Fin n) : σ x ≠ x := by
  intro hx
  have hall : ∀ j : ℕ, (σ^[j]) x = x := fun j => Function.iterate_fixed hx j
  obtain ⟨j0, hj0⟩ := hcyc x ⟨0, by omega⟩
  obtain ⟨j1, hj1⟩ := hcyc x ⟨1, by omega⟩
  rw [hall] at hj0 hj1
  have := hj0.symm.trans hj1
  simp [Fin.ext_iff] at this

theorem good_cases {n : ℕ} (σ : Equiv.Perm (Fin n)) (hn : 2 ≤ n)
    (hcyc : ∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y) (π : Equiv.Perm (Fin n))
    (hπ : ∀ i, π i = i ∨ π i = σ i) : π = 1 ∨ π = σ := by
  by_cases hid : ∀ i, π i = i
  · left; ext i; simp [hid i]
  · right
    obtain ⟨i0, hi0⟩ := not_forall.mp hid
    have h0 : π i0 = σ i0 := (hπ i0).resolve_left hi0
    have key : ∀ j : ℕ, π ((σ^[j]) i0) = σ ((σ^[j]) i0) := by
      intro j
      induction j with
      | zero => simpa using h0
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        rcases hπ (σ ((σ^[j]) i0)) with h | h
        · exfalso
          have h2 : π (σ ((σ^[j]) i0)) = π ((σ^[j]) i0) := by rw [h, ih]
          exact fix_free σ hn hcyc _ (π.injective h2)
        · exact h
    ext y
    obtain ⟨j, rfl⟩ := hcyc i0 y
    rw [key j]

theorem no_swap {n : ℕ} (σ : Equiv.Perm (Fin n)) (hn : 3 ≤ n)
    (hcyc : ∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y) (a b : Fin n)
    (h1 : σ a = b) (h2 : σ b = a) : False := by
  have hall : ∀ j : ℕ, (σ^[j]) a = a ∨ (σ^[j]) a = b := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with e | e <;> rw [e] <;> simp [h1, h2]
  have hsub : (Finset.univ : Finset (Fin n)) ⊆ {a, b} := by
    intro y _
    obtain ⟨j, rfl⟩ := hcyc a y
    rcases hall j with e | e <;> simp [e]
  have h3 := Finset.card_le_card hsub
  have h4 : ({a, b} : Finset (Fin n)).card ≤ 2 := Finset.card_insert_le _ _
  simp only [Finset.card_univ, Fintype.card_fin] at h3
  omega

/-! ## Labels and the trail property -/

theorem card_pair_inter {α : Type*} [DecidableEq α] (a b : α) (hab : a ≠ b) (Q : Finset α) :
    (({a, b} : Finset α) ∩ Q).card = (if a ∈ Q then 1 else 0) + (if b ∈ Q then 1 else 0) := by
  by_cases ha : a ∈ Q <;> by_cases hb : b ∈ Q <;>
    simp [Finset.insert_inter_of_mem, Finset.insert_inter_of_notMem, ha, hb, hab]

def EqPar {n h : ℕ} (σ : Equiv.Perm (Fin n)) (ℓ : Fin n → Fin (h+1)) (a b : Fin n) : Prop :=
  (ℓ a = ℓ (σ a) ∧ ℓ b = ℓ (σ b)) ∨ s(ℓ a, ℓ (σ a)) = s(ℓ b, ℓ (σ b))

def Trail {n h : ℕ} (σ : Equiv.Perm (Fin n)) (ℓ : Fin n → Fin (h+1)) : Prop :=
  ∀ a b, a ≠ b → ¬ EqPar σ ℓ a b

theorem par_pair {n h : ℕ} [DecidableEq (Fin n)] (σ : Equiv.Perm (Fin n))
    (ℓ : Fin n → Fin (h+1)) (P : Fin h → Finset (Fin n)) (hP : ∀ j i, i ∈ P j ↔ ℓ i = j.succ)
    (a b : Fin n) (hab : a ≠ b) :
    (∀ j, (({a, b} : Finset (Fin n)) ∩ P j).card % 2 =
        (({σ a, σ b} : Finset (Fin n)) ∩ P j).card % 2) ↔ EqPar σ ℓ a b := by
  have hab' : σ a ≠ σ b := fun e => hab (σ.injective e)
  simp only [card_pair_inter _ _ hab, card_pair_inter _ _ hab', hP]
  rw [EqPar, ← par_iff (0 : Fin (h+1)) (ℓ a) (ℓ (σ a)) (ℓ b) (ℓ (σ b))]
  constructor
  · intro H v hv
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hv
    exact H j
  · intro H j
    exact H j.succ (Fin.succ_ne_zero j)

theorem works_iff {n h : ℕ} [inst : DecidableEq (Fin n)] (σ : Equiv.Perm (Fin n)) (hn : 3 ≤ n)
    (hcyc : ∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y)
    (ℓ : Fin n → Fin (h+1)) (P : Fin h → Finset (Fin n))
    (hP : ∀ j i, i ∈ P j ↔ ℓ i = j.succ) :
    (∀ (U : Finset (Fin n)) (π ρ : Equiv.Perm (Fin n)), U.card = 2 →
      (fun π : Equiv.Perm (Fin n) => ∀ i, π i = i ∨ π i = σ i) π →
      (fun π : Equiv.Perm (Fin n) => ∀ i, π i = i ∨ π i = σ i) ρ →
      let S := U.image (fun i => π i)
      let T := U.image (fun i => ρ i)
      (∀ j, (S ∩ P j).card % 2 = (T ∩ P j).card % 2) → S = T) ↔ Trail σ ℓ := by
  constructor
  · intro W a b hab hE
    have hU : ({a, b} : Finset (Fin n)).card = 2 := Finset.card_pair_eq_two_iff.mpr hab
    have W' := W {a, b} 1 σ hU (fun i => Or.inl rfl) (fun i => Or.inr rfl)
    simp only [Finset.image_insert, Finset.image_singleton, Equiv.Perm.one_apply] at W'
    have heq := W' ((par_pair σ ℓ P hP a b hab).mpr hE)
    have ha : a ∈ ({σ a, σ b} : Finset (Fin n)) := by rw [← heq]; simp
    have hb : b ∈ ({σ a, σ b} : Finset (Fin n)) := by rw [← heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with ha | ha
    · exact fix_free σ (by omega) hcyc a ha.symm
    rcases hb with hb | hb
    · exact no_swap σ hn hcyc a b hb.symm ha.symm
    · exact fix_free σ (by omega) hcyc b hb.symm
  · intro T U π ρ hU hπ hρ
    intro S T' hpar
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hU
    rcases good_cases σ (by omega) hcyc π hπ with h1 | h1 <;>
    rcases good_cases σ (by omega) hcyc ρ hρ with h2 | h2
    · simp only [S, T', h1, h2]
    · exfalso
      simp only [S, T', h1, h2, Finset.image_insert, Finset.image_singleton,
        Equiv.Perm.one_apply] at hpar
      exact T a b hab ((par_pair σ ℓ P hP a b hab).mp hpar)
    · exfalso
      simp only [S, T', h1, h2, Finset.image_insert, Finset.image_singleton,
        Equiv.Perm.one_apply] at hpar
      exact T a b hab ((par_pair σ ℓ P hP a b hab).mp (fun j => (hpar j).symm))
    · simp only [S, T', h1, h2]

theorem exists_label {n h : ℕ} (P : Fin h → Finset (Fin n))
    (hd : ∀ i j, i ≠ j → Disjoint (P i) (P j)) :
    ∃ ℓ : Fin n → Fin (h+1), ∀ j i, i ∈ P j ↔ ℓ i = j.succ := by
  classical
  refine ⟨fun i => if hi : ∃ j, i ∈ P j then (Classical.choose hi).succ else 0, ?_⟩
  intro j i
  constructor
  · intro hij
    have hi : ∃ j, i ∈ P j := ⟨j, hij⟩
    simp only [dif_pos hi]
    congr 1
    by_contra hne
    exact Finset.disjoint_left.mp (hd _ _ hne) (Classical.choose_spec hi) hij
  · intro h1
    by_cases hi : ∃ j, i ∈ P j
    · simp only [dif_pos hi] at h1
      have := Fin.succ_injective _ h1
      rw [← this]; exact Classical.choose_spec hi
    · simp only [dif_neg hi] at h1; exact absurd h1.symm (Fin.succ_ne_zero _)

/-! ## Counting visits, darts and edges along a trail -/

section count
variable {n h : ℕ} (σ : Equiv.Perm (Fin n)) (ℓ : Fin n → Fin (h+1))

def vis (v : Fin (h+1)) : ℕ := (univ.filter (fun i => ℓ i = v)).card
def dart (v u : Fin (h+1)) : ℕ := (univ.filter (fun i => ℓ i = v ∧ ℓ (σ i) = u)).card
def ecount (v u : Fin (h+1)) : ℕ := (univ.filter (fun i => s(ℓ i, ℓ (σ i)) = s(v, u))).card
def deg (v : Fin (h+1)) : ℕ := ∑ u ∈ univ.erase v, ecount σ ℓ v u
def loopSet : Finset (Fin (h+1)) := univ.filter (fun v => ∃ i, ℓ i = v ∧ ℓ (σ i) = v)

theorem sum_vis : ∑ v, vis ℓ v = n := by
  unfold vis
  rw [← Finset.card_eq_sum_card_fiberwise (f := ℓ) (s := univ) (t := univ)
    (fun _ _ => mem_univ _)]
  simp

theorem sum_dart_left (v : Fin (h+1)) : ∑ u, dart σ ℓ v u = vis ℓ v := by
  unfold dart vis
  rw [Finset.card_eq_sum_card_fiberwise (f := fun i => ℓ (σ i))
    (s := univ.filter (fun i => ℓ i = v)) (t := univ) (fun _ _ => mem_univ _)]
  simp only [Finset.filter_filter]

theorem sum_dart_right (v : Fin (h+1)) : ∑ u, dart σ ℓ u v = vis ℓ v := by
  unfold dart vis
  have h1 : (univ.filter (fun i => ℓ (σ i) = v)).card = (univ.filter (fun i => ℓ i = v)).card :=
    Finset.card_equiv σ (fun i => by simp)
  rw [← h1, Finset.card_eq_sum_card_fiberwise (f := ℓ)
    (s := univ.filter (fun i => ℓ (σ i) = v)) (t := univ) (fun _ _ => mem_univ _)]
  simp only [Finset.filter_filter]
  apply Finset.sum_congr rfl
  intro u _
  congr 1
  ext i
  simp [and_comm]

theorem ecount_eq (v u : Fin (h+1)) (huv : v ≠ u) :
    ecount σ ℓ v u = dart σ ℓ v u + dart σ ℓ u v := by
  unfold ecount dart
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext i; simp [Sym2.eq_iff]
  · rw [Finset.disjoint_left]
    intro i hi hi'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
    exact huv (hi.1.symm.trans hi'.1)

theorem ecount_symm (v u : Fin (h+1)) : ecount σ ℓ v u = ecount σ ℓ u v := by
  unfold ecount
  rw [Sym2.eq_swap (a := v) (b := u)]

theorem ecount_le_one (T : Trail σ ℓ) (v u : Fin (h+1)) : ecount σ ℓ v u ≤ 1 := by
  unfold ecount
  rw [Finset.card_le_one]
  intro i hi k hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hk
  by_contra hne
  exact T i k hne (Or.inr (hi.trans hk.symm))

theorem dart_diag_le_one (T : Trail σ ℓ) (v : Fin (h+1)) : dart σ ℓ v v ≤ 1 := by
  unfold dart
  rw [Finset.card_le_one]
  intro i hi k hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hk
  by_contra hne
  exact T i k hne (Or.inl ⟨hi.1.trans hi.2.symm, hk.1.trans hk.2.symm⟩)

theorem loopSet_card (T : Trail σ ℓ) : (loopSet σ ℓ).card ≤ 1 := by
  unfold loopSet
  rw [Finset.card_le_one]
  intro v hv u hu
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv hu
  obtain ⟨i, hi1, hi2⟩ := hv
  obtain ⟨k, hk1, hk2⟩ := hu
  by_cases hik : i = k
  · subst hik; exact hi1.symm.trans hk1
  · exact absurd (Or.inl ⟨hi1.trans hi2.symm, hk1.trans hk2.symm⟩) (T i k hik)

theorem dart_diag_mem (T : Trail σ ℓ) (v : Fin (h+1)) (hv : v ∈ loopSet σ ℓ) :
    dart σ ℓ v v = 1 := by
  apply le_antisymm (dart_diag_le_one σ ℓ T v)
  unfold loopSet at hv
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
  obtain ⟨i, hi⟩ := hv
  unfold dart
  exact Finset.card_pos.mpr ⟨i, by simp [hi]⟩

theorem dart_diag_not_mem (v : Fin (h+1)) (hv : v ∉ loopSet σ ℓ) : dart σ ℓ v v = 0 := by
  unfold dart
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ hi
  apply hv
  unfold loopSet
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨i, hi⟩

theorem vis_ge_two (v : Fin (h+1)) (hn : 2 ≤ n)
    (hcyc : ∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y) (hv : v ∈ loopSet σ ℓ) : 2 ≤ vis ℓ v := by
  unfold loopSet at hv
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
  obtain ⟨i, hi1, hi2⟩ := hv
  unfold vis
  have hsub : ({i, σ i} : Finset (Fin n)) ⊆ univ.filter (fun k => ℓ k = v) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> simp [hi1, hi2]
  have := Finset.card_le_card hsub
  rw [Finset.card_pair_eq_two_iff.mpr (fix_free σ hn hcyc i).symm] at this
  exact this

theorem deg_eq (v : Fin (h+1)) : deg σ ℓ v + 2 * dart σ ℓ v v = 2 * vis ℓ v := by
  unfold deg
  have e1 : ∑ u ∈ univ.erase v, ecount σ ℓ v u =
      ∑ u ∈ univ.erase v, dart σ ℓ v u + ∑ u ∈ univ.erase v, dart σ ℓ u v := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u hu
    exact ecount_eq σ ℓ v u (Finset.ne_of_mem_erase hu).symm
  have e2 : dart σ ℓ v v + ∑ u ∈ univ.erase v, dart σ ℓ v u = ∑ u, dart σ ℓ v u :=
    Finset.add_sum_erase univ (fun u => dart σ ℓ v u) (mem_univ v)
  have e3 : dart σ ℓ v v + ∑ u ∈ univ.erase v, dart σ ℓ u v = ∑ u, dart σ ℓ u v :=
    Finset.add_sum_erase univ (fun u => dart σ ℓ u v) (mem_univ v)
  rw [sum_dart_left] at e2
  rw [sum_dart_right] at e3
  omega

theorem deg_le (T : Trail σ ℓ) (v : Fin (h+1)) : deg σ ℓ v ≤ h := by
  unfold deg
  calc ∑ u ∈ univ.erase v, ecount σ ℓ v u ≤ ∑ u ∈ univ.erase v, 1 :=
        Finset.sum_le_sum (fun u _ => ecount_le_one σ ℓ T v u)
    _ = h := by simp [Finset.card_erase_of_mem]

theorem eg_deg (T : Trail σ ℓ) (S : Finset (Fin (h+1))) :
    S.sum (deg σ ℓ) ≤ S.card * (S.card - 1) +
      (univ \ S).sum (fun v => min S.card (deg σ ℓ v)) := by
  have hsplit : ∀ v ∈ S, deg σ ℓ v =
      ∑ u ∈ S.erase v, ecount σ ℓ v u + ∑ u ∈ univ \ S, ecount σ ℓ v u := by
    intro v hv
    unfold deg
    rw [← Finset.sum_union]
    · congr 1
      ext u
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_sdiff, true_and]
      constructor
      · intro hu
        by_cases huS : u ∈ S
        · left; exact ⟨hu, huS⟩
        · right; exact huS
      · rintro (⟨h1, _⟩ | h1)
        · exact h1
        · rintro rfl; exact h1 hv
    · rw [Finset.disjoint_left]
      intro u hu hu'
      simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and] at hu hu'
      exact hu' hu.2
  have b1 : ∀ v ∈ S, ∑ u ∈ S.erase v, ecount σ ℓ v u ≤ S.card - 1 := by
    intro v hv
    calc ∑ u ∈ S.erase v, ecount σ ℓ v u ≤ ∑ u ∈ S.erase v, 1 :=
          Finset.sum_le_sum (fun u _ => ecount_le_one σ ℓ T v u)
      _ = S.card - 1 := by simp [Finset.card_erase_of_mem hv]
  have b2 : ∀ u ∈ univ \ S, ∑ v ∈ S, ecount σ ℓ u v ≤ min S.card (deg σ ℓ u) := by
    intro u hu
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hu
    apply le_min
    · calc ∑ v ∈ S, ecount σ ℓ u v ≤ ∑ v ∈ S, 1 :=
            Finset.sum_le_sum (fun v _ => ecount_le_one σ ℓ T u v)
        _ = S.card := by simp
    · unfold deg
      apply Finset.sum_le_sum_of_subset
      intro v hv
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      rintro rfl
      exact hu hv
  have e3 : ∑ v ∈ S, ∑ u ∈ univ \ S, ecount σ ℓ v u = ∑ u ∈ univ \ S, ∑ v ∈ S, ecount σ ℓ u v := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    exact ecount_symm σ ℓ v u
  calc S.sum (deg σ ℓ)
      = ∑ v ∈ S, (∑ u ∈ S.erase v, ecount σ ℓ v u + ∑ u ∈ univ \ S, ecount σ ℓ v u) :=
        Finset.sum_congr rfl hsplit
    _ = ∑ v ∈ S, ∑ u ∈ S.erase v, ecount σ ℓ v u + ∑ v ∈ S, ∑ u ∈ univ \ S, ecount σ ℓ v u :=
        Finset.sum_add_distrib
    _ ≤ ∑ v ∈ S, (S.card - 1) + ∑ u ∈ univ \ S, min S.card (deg σ ℓ u) := by
        rw [e3]
        exact add_le_add (Finset.sum_le_sum b1) (Finset.sum_le_sum b2)
    _ = S.card * (S.card - 1) + (univ \ S).sum (fun v => min S.card (deg σ ℓ v)) := by
        simp

theorem sum_dart_diag (T : Trail σ ℓ) : ∑ v, dart σ ℓ v v ≤ 1 := by
  classical
  have : ∀ v, dart σ ℓ v v = if v ∈ loopSet σ ℓ then 1 else 0 := by
    intro v
    split_ifs with hv
    · exact dart_diag_mem σ ℓ T v hv
    · exact dart_diag_not_mem σ ℓ v hv
  rw [Finset.sum_congr rfl (fun v _ => this v), Finset.sum_boole]
  simpa using loopSet_card σ ℓ T

theorem vis_le (T : Trail σ ℓ) (v : Fin (h+1)) : vis ℓ v ≤ h / 2 + dart σ ℓ v v := by
  have := deg_eq σ ℓ v
  have := deg_le σ ℓ T v
  omega

theorem conj2_core (T : Trail σ ℓ) :
    n ≤ (h+1)*(h/2)+1 ∧ vis ℓ 0 ≤ h/2 + 1 := by
  constructor
  · have h1 : ∑ v, vis ℓ v ≤ ∑ v, (h / 2 + dart σ ℓ v v) := Finset.sum_le_sum (fun v _ => vis_le σ ℓ T v)
    rw [Finset.sum_add_distrib, sum_vis] at h1
    have h2 := sum_dart_diag σ ℓ T
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
    nlinarith
  · have := vis_le σ ℓ T 0
    have := dart_diag_le_one σ ℓ T 0
    omega

end count

/-! ## An explicit closed trail for the extremal order -/

def gl (N : ℕ) : ℕ := 2 * N + N % 2

def gw (N t : ℕ) : ℕ :=
  if t < 2 * N then (if t % 2 = 0 then t / 2 else (if (t / 2) % 2 = 0 then N else N + 1))
  else if t = 2 * N ∧ N % 2 = 1 then N + 1 else 0

def tl : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | (N+2) => gl N + tl N

def tw : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, _ => 0
  | (N+2), t => if t < gl N then gw N t else tw N (t - gl N)

def dcode (N lo hi : ℕ) : ℕ :=
  if hi = N then (if lo % 2 = 0 then 2 * lo else 2 * lo - 1)
  else if lo = N then 2 * N - 1
  else if lo = 0 then (if N % 2 = 0 then 2 * N - 1 else 2 * N)
  else if lo % 2 = 1 then 2 * lo else 2 * lo - 1

def dsym (N x y : ℕ) : ℕ := if x ≤ y then dcode N x y else dcode N y x

theorem dsym_comm (N x y : ℕ) : dsym N x y = dsym N y x := by
  unfold dsym
  split_ifs with h1 h2 h2
  · rw [le_antisymm h1 h2]
  · rfl
  · rfl
  · omega

theorem gw_ge (N t : ℕ) (ht : gl N ≤ t) : gw N t = 0 := by
  unfold gw gl at *; split_ifs <;> omega

theorem gw_le (N t : ℕ) : gw N t ≤ N + 1 := by
  unfold gw; split_ifs <;> omega

theorem gw_ne (N t : ℕ) (ht : t < gl N) : gw N t ≠ gw N (t+1) := by
  unfold gw gl at *; split_ifs <;> omega

theorem gw_big (N t : ℕ) (ht : t < gl N) : N ≤ gw N t ∨ N ≤ gw N (t+1) := by
  unfold gw gl at *; split_ifs <;> omega

theorem gw_zero_iff (N t : ℕ) (hN : 1 ≤ N) (ht : t < gl N) : gw N t = 0 ↔ t = 0 := by
  constructor
  · intro h0; unfold gw gl at *; split_ifs at h0 <;> omega
  · rintro rfl; unfold gw; split_ifs <;> omega

theorem gw_even (N j : ℕ) (hj : j < N) : gw N (2*j) = j := by
  unfold gw; split_ifs <;> omega

theorem gw_odd (N j : ℕ) (hj : j < N) :
    gw N (2*j+1) = if j % 2 = 0 then N else N+1 := by
  unfold gw
  rw [if_pos (by omega), if_neg (by omega), show (2*j+1)/2 = j by omega]

theorem gw_two (N : ℕ) : gw N (2*N) = if N % 2 = 1 then N+1 else 0 := by
  unfold gw; split_ifs <;> omega

theorem gw_two1 (N : ℕ) : gw N (2*N+1) = 0 := by
  unfold gw; split_ifs <;> omega

theorem gw_code (N t : ℕ) (ht : t < gl N) : dsym N (gw N t) (gw N (t+1)) = t := by
  unfold gl at ht
  rcases Nat.even_or_odd' t with ⟨j, rfl | rfl⟩
  · by_cases hj : j < N
    · rw [gw_even N j hj, gw_odd N j hj]
      by_cases hj2 : j % 2 = 0
      · rw [if_pos hj2, dsym, if_pos (show j ≤ N by omega), dcode, if_pos (show N = N from rfl),
          if_pos hj2]
      · rw [if_neg hj2, dsym, if_pos (show j ≤ N + 1 by omega), dcode,
          if_neg (show ¬ (N + 1 = N) by omega), if_neg (show ¬ (j = N) by omega),
          if_neg (show ¬ (j = 0) by omega), if_pos (show j % 2 = 1 by omega)]
    · have hjN : j = N := by omega
      rw [hjN, gw_two, gw_two1, if_pos (show N % 2 = 1 by omega), dsym,
        if_neg (show ¬ (N + 1 ≤ 0) by omega), dcode, if_neg (show ¬ (N + 1 = N) by omega),
        if_neg (show ¬ (0 = N) by omega), if_pos (show (0:ℕ) = 0 from rfl),
        if_neg (show ¬ (N % 2 = 0) by omega)]
  · have hj : j < N := by omega
    rw [gw_odd N j hj, show 2*j+1+1 = 2*(j+1) by ring]
    by_cases hj1 : j + 1 < N
    · rw [gw_even N (j+1) hj1]
      by_cases hj2 : j % 2 = 0
      · rw [if_pos hj2, dsym, if_neg (show ¬ (N ≤ j + 1) by omega), dcode,
          if_pos (show N = N from rfl), if_neg (show ¬ ((j+1) % 2 = 0) by omega)]
        all_goals omega
      · rw [if_neg hj2, dsym, if_neg (show ¬ (N + 1 ≤ j + 1) by omega), dcode,
          if_neg (show ¬ (N + 1 = N) by omega), if_neg (show ¬ (j + 1 = N) by omega),
          if_neg (show ¬ (j + 1 = 0) by omega), if_neg (show ¬ ((j+1) % 2 = 1) by omega)]
        all_goals omega
    · have hjN : j + 1 = N := by omega
      rw [hjN, gw_two]
      by_cases hj2 : j % 2 = 0
      · rw [if_pos hj2, if_pos (show N % 2 = 1 by omega), dsym,
          if_pos (show N ≤ N + 1 by omega), dcode, if_neg (show ¬ (N + 1 = N) by omega),
          if_pos (show N = N from rfl)]
        all_goals omega
      · rw [if_neg hj2, if_neg (show ¬ (N % 2 = 1) by omega), dsym,
          if_neg (show ¬ (N + 1 ≤ 0) by omega), dcode, if_neg (show ¬ (N + 1 = N) by omega),
          if_neg (show ¬ (0 = N) by omega), if_pos (show (0:ℕ) = 0 from rfl),
          if_pos (show N % 2 = 0 by omega)]
        all_goals omega

theorem gw_inj (N t t' : ℕ) (ht : t < gl N) (ht' : t' < gl N)
    (he : s(gw N t, gw N (t+1)) = s(gw N t', gw N (t'+1))) : t = t' := by
  rw [Sym2.eq_iff] at he
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← gw_code N t ht, ← gw_code N t' ht', h1, h2]
  · rw [← gw_code N t ht, ← gw_code N t' ht', h1, h2, dsym_comm]

theorem tw_zero_start : ∀ N : ℕ, tw N 0 = 0
  | 0 => rfl
  | 1 => rfl
  | N+2 => by
    simp only [tw]
    split_ifs with h
    · unfold gw; split_ifs <;> omega
    · rw [Nat.zero_sub]; exact tw_zero_start N

theorem tw_ge : ∀ (N t : ℕ), tl N ≤ t → tw N t = 0
  | 0, _, _ => rfl
  | 1, _, _ => rfl
  | N+2, t, ht => by
    simp only [tl] at ht
    simp only [tw]
    rw [if_neg (by omega)]
    exact tw_ge N (t - gl N) (by omega)

theorem tw_step_lt (N t : ℕ) (ht : t < gl N) : tw (N+2) t = gw N t := by
  simp only [tw]; rw [if_pos ht]

theorem tw_step_ge (N t : ℕ) (ht : gl N ≤ t) : tw (N+2) t = tw N (t - gl N) := by
  simp only [tw]; rw [if_neg (by omega)]

theorem tw_step_succ (N t : ℕ) (ht : t < gl N) : tw (N+2) (t+1) = gw N (t+1) := by
  by_cases h : t + 1 < gl N
  · exact tw_step_lt N (t+1) h
  · rw [tw_step_ge N (t+1) (by omega), show t + 1 - gl N = 0 by omega, tw_zero_start,
      gw_ge N (t+1) (by omega)]

theorem tw_lt : ∀ (N t : ℕ), tw N t < N ∨ tw N t = 0
  | 0, _ => Or.inr rfl
  | 1, _ => Or.inr rfl
  | N+2, t => by
    by_cases h : t < gl N
    · rw [tw_step_lt N t h]; have := gw_le N t; left; omega
    · rw [tw_step_ge N t (by omega)]
      rcases tw_lt N (t - gl N) with h1 | h1
      · left; omega
      · right; exact h1

theorem tw_ne : ∀ (N t : ℕ), t < tl N → tw N t ≠ tw N (t+1)
  | 0, _, h => by simp [tl] at h
  | 1, _, h => by simp [tl] at h
  | N+2, t, ht => by
    simp only [tl] at ht
    by_cases h : t < gl N
    · rw [tw_step_lt N t h, tw_step_succ N t h]; exact gw_ne N t h
    · rw [tw_step_ge N t (by omega), tw_step_ge N (t+1) (by omega),
        show t + 1 - gl N = (t - gl N) + 1 by omega]
      exact tw_ne N (t - gl N) (by omega)

theorem tw_inj : ∀ (N t t' : ℕ), t < tl N → t' < tl N →
    s(tw N t, tw N (t+1)) = s(tw N t', tw N (t'+1)) → t = t'
  | 0, _, _, h, _, _ => by simp [tl] at h
  | 1, _, _, h, _, _ => by simp [tl] at h
  | N+2, t, t', ht, ht', he => by
    simp only [tl] at ht ht'
    by_cases h : t < gl N <;> by_cases h' : t' < gl N
    · rw [tw_step_lt N t h, tw_step_succ N t h, tw_step_lt N t' h', tw_step_succ N t' h'] at he
      exact gw_inj N t t' h h' he
    · exfalso
      rw [tw_step_lt N t h, tw_step_succ N t h, tw_step_ge N t' (by omega),
        tw_step_ge N (t'+1) (by omega)] at he
      have hN : 1 ≤ N := by unfold gl at h; omega
      have a1 := tw_lt N (t' - gl N)
      have a2 := tw_lt N (t' + 1 - gl N)
      have b := gw_big N t h
      rw [Sym2.eq_iff] at he
      omega
    · exfalso
      rw [tw_step_lt N t' h', tw_step_succ N t' h', tw_step_ge N t (by omega),
        tw_step_ge N (t+1) (by omega)] at he
      have hN : 1 ≤ N := by unfold gl at h'; omega
      have a1 := tw_lt N (t - gl N)
      have a2 := tw_lt N (t + 1 - gl N)
      have b := gw_big N t' h'
      rw [Sym2.eq_iff] at he
      omega
    · rw [tw_step_ge N t (by omega), tw_step_ge N (t+1) (by omega),
        tw_step_ge N t' (by omega), tw_step_ge N (t'+1) (by omega),
        show t + 1 - gl N = (t - gl N) + 1 by omega,
        show t' + 1 - gl N = (t' - gl N) + 1 by omega] at he
      have := tw_inj N (t - gl N) (t' - gl N) (by omega) (by omega) he
      omega

theorem tw_zero_count : ∀ N, ((range (tl N)).filter (fun t => tw N t = 0)).card = (N-1)/2
  | 0 => by simp [tl]
  | 1 => by simp [tl]
  | N+2 => by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [tl, gl]
    · have ih := tw_zero_count N
      rw [Finset.card_filter] at ih ⊢
      simp only [tl]
      rw [Finset.sum_range_add]
      have e1 : ∑ x ∈ range (gl N), (if tw (N+2) x = 0 then 1 else 0) = 1 := by
        rw [Finset.sum_congr rfl (g := fun x => if x = 0 then 1 else 0)]
        · rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (by unfold gl; omega))]
        · intro x hx
          rw [Finset.mem_range] at hx
          rw [tw_step_lt N x hx]
          simp only [gw_zero_iff N x hN hx]
      have e2 : ∑ x ∈ range (tl N), (if tw (N+2) (gl N + x) = 0 then 1 else 0) =
          ∑ x ∈ range (tl N), (if tw N x = 0 then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [tw_step_ge N _ (by omega), Nat.add_sub_cancel_left]
      rw [e1, e2, ih]
      omega

theorem tl_formula : ∀ N, tl (N+1) = (N+1) * (N/2)
  | 0 => rfl
  | 1 => by simp [tl, gl]
  | N+2 => by
    have ih := tl_formula N
    show gl (N+1) + tl (N+1) = (N+3) * ((N+2)/2)
    rw [ih]
    unfold gl
    have h1 : (N + 2) / 2 = N / 2 + 1 := by omega
    rw [h1]
    have h2 := Nat.div_add_mod N 2
    have h3 : (N+1) % 2 + N % 2 = 1 := by omega
    nlinarith

/-! ## From the cycle to positions -/

theorem orbit_inj {n : ℕ} (σ : Equiv.Perm (Fin n))
    (hcyc : ∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y)
    (x0 : Fin n) : Function.Injective (fun k : Fin n => (σ^[k.val]) x0) := by
  have key : ∀ a b : Fin n, a.val < b.val → (σ^[a.val]) x0 = (σ^[b.val]) x0 → False := by
    intro a b hlt hab
    have hb := b.isLt
    have hp : (σ^[b.val - a.val]) x0 = x0 := by
      apply σ.injective.iterate a.val
      rw [← Function.iterate_add_apply, show a.val + (b.val - a.val) = b.val by omega]
      exact hab.symm
    have hper : Function.IsPeriodicPt σ (b.val - a.val) x0 := hp
    have hsub : (univ : Finset (Fin n)) ⊆
        (Finset.range (b.val - a.val)).image (fun i => (σ^[i]) x0) := by
      intro y _
      obtain ⟨j, rfl⟩ := hcyc x0 y
      rw [Finset.mem_image]
      exact ⟨j % (b.val - a.val), Finset.mem_range.mpr (Nat.mod_lt _ (by omega)),
        hper.iterate_mod_apply j⟩
    have := (Finset.card_le_card hsub).trans Finset.card_image_le
    simp only [Finset.card_univ, Fintype.card_fin, Finset.card_range] at this
    omega
  intro a b hab
  simp only at hab
  by_contra hne
  have hne' : a.val ≠ b.val := fun e => hne (Fin.ext e)
  rcases Nat.lt_or_gt_of_ne hne' with h | h
  · exact key a b h hab
  · exact key b a h hab.symm

theorem orbit_wrap {n : ℕ} (σ : Equiv.Perm (Fin n))
    (hcyc : ∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y) (x0 : Fin n) : (σ^[n]) x0 = x0 := by
  have hsurj : Function.Surjective (fun k : Fin n => (σ^[k.val]) x0) :=
    Finite.injective_iff_surjective.mp (orbit_inj σ hcyc x0)
  obtain ⟨k, hk⟩ := hsurj ((σ^[n]) x0)
  simp only at hk
  have hk' := k.isLt
  by_cases hk0 : k.val = 0
  · rw [hk0] at hk; exact hk.symm
  · exfalso
    have h1 : (σ^[n - k.val]) x0 = x0 := by
      apply σ.injective.iterate k.val
      rw [← Function.iterate_add_apply, show k.val + (n - k.val) = n by omega]
      exact hk.symm
    have h2 := orbit_inj σ hcyc x0
      (show (fun k : Fin n => (σ^[k.val]) x0) ⟨n - k.val, by omega⟩ =
        (fun k : Fin n => (σ^[k.val]) x0) ⟨0, by omega⟩ by simpa using h1)
    simp [Fin.ext_iff] at h2
    omega

theorem trail_of_word {n h : ℕ} (σ : Equiv.Perm (Fin n)) (hn : 1 ≤ n)
    (hcyc : ∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y)
    (W : ℕ → ℕ) (hW : ∀ p, W p < h + 1) (hW0 : W n = W 0)
    (hT : ∀ p p', p < n → p' < n → p ≠ p' →
      ¬((W p = W (p+1) ∧ W p' = W (p'+1)) ∨ s(W p, W (p+1)) = s(W p', W (p'+1)))) :
    ∃ ℓ : Fin n → Fin (h+1), Trail σ ℓ ∧
      ∀ v : Fin (h+1), vis ℓ v = ((Finset.range n).filter (fun p => W p = v.val)).card := by
  set x0 : Fin n := ⟨0, by omega⟩
  have hinj := orbit_inj σ hcyc x0
  have hbij : Function.Bijective (fun k : Fin n => (σ^[k.val]) x0) :=
    ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  set e := Equiv.ofBijective _ hbij with he_def
  have he : ∀ k : Fin n, e k = (σ^[k.val]) x0 := fun k => rfl
  have hsucc : ∀ k : Fin n, ∃ k' : Fin n, σ (e k) = e k' ∧ W k'.val = W (k.val + 1) := by
    intro k
    have h1 : (σ^[k.val + 1]) x0 = σ ((σ^[k.val]) x0) := Function.iterate_succ_apply' _ _ _
    by_cases hk : k.val + 1 < n
    · refine ⟨⟨k.val + 1, hk⟩, ?_, rfl⟩
      rw [he, he, ← h1]
    · refine ⟨⟨0, by omega⟩, ?_, ?_⟩
      · rw [he, he, ← h1, show k.val + 1 = n by omega, orbit_wrap σ hcyc x0]
        rfl
      · show W 0 = W (k.val + 1)
        rw [show k.val + 1 = n by omega, hW0]
  let ℓ : Fin n → Fin (h+1) := fun i => ⟨W (e.symm i).val, hW _⟩
  have hℓ : ∀ k : Fin n, ℓ (e k) = ⟨W k.val, hW _⟩ := by
    intro k
    simp only [ℓ, Equiv.symm_apply_apply]
  refine ⟨ℓ, ?_, ?_⟩
  · intro a b hab hE
    obtain ⟨k, rfl⟩ := e.surjective a
    obtain ⟨k', rfl⟩ := e.surjective b
    obtain ⟨q, hq1, hq2⟩ := hsucc k
    obtain ⟨q', hq1', hq2'⟩ := hsucc k'
    have hkk : k.val ≠ k'.val := fun hh => hab (by rw [Fin.ext hh])
    apply hT k.val k'.val k.isLt k'.isLt hkk
    unfold EqPar at hE
    rw [hq1, hq1'] at hE
    simp only [hℓ] at hE
    rw [← hq2, ← hq2']
    simp only [Fin.mk.injEq, Sym2.eq_iff] at hE ⊢
    exact hE
  · intro v
    unfold vis
    have h1 : (univ.filter (fun i => ℓ i = v)).card =
        (univ.filter (fun k : Fin n => W k.val = v.val)).card :=
      Finset.card_equiv e.symm (fun i => by simp [ℓ, Fin.ext_iff])
    rw [h1, Finset.card_filter, Finset.card_filter]
    exact Fin.sum_univ_eq_sum_range (fun p => if W p = v.val then 1 else 0) n

theorem disj_of_label {n h : ℕ} (ℓ : Fin n → Fin (h+1)) (P : Fin h → Finset (Fin n))
    (hP : ∀ j i, i ∈ P j ↔ ℓ i = j.succ) : ∀ i j, i ≠ j → Disjoint (P i) (P j) := by
  intro i j hij
  rw [Finset.disjoint_left]
  intro x hx hx'
  rw [hP] at hx hx'
  exact hij (Fin.succ_injective _ (hx.symm.trans hx'))

/-- The extremal word: a loop at label 0 followed by the explicit tour `tw (h+1)`. -/
def xw (h p : ℕ) : ℕ := if p = 0 then 0 else tw (h+1) (p-1)

theorem xw_zero (h : ℕ) : xw h 0 = 0 := by
  unfold xw; rw [if_pos rfl]

theorem xw_succ (h p : ℕ) : xw h (p+1) = tw (h+1) p := by
  unfold xw; rw [if_neg (Nat.succ_ne_zero p), Nat.add_sub_cancel]

theorem xw_props (h : ℕ) :
    let n := tl (h+1) + 1
    (∀ p, xw h p < h + 1) ∧ xw h n = xw h 0 ∧
      (∀ p p', p < n → p' < n → p ≠ p' →
        ¬((xw h p = xw h (p+1) ∧ xw h p' = xw h (p'+1)) ∨
          s(xw h p, xw h (p+1)) = s(xw h p', xw h (p'+1)))) ∧
      ((Finset.range n).filter (fun p => xw h p = 0)).card = h/2 + 1 := by
  intro n
  have hn : n = tl (h+1) + 1 := rfl
  have hloop : ∀ p, p < n → xw h p = xw h (p+1) → p = 0 := by
    intro p hp heq
    rcases p with _ | q
    · rfl
    · exfalso
      rw [xw_succ, xw_succ] at heq
      exact tw_ne (h+1) q (by omega) heq
  have h01 : xw h 0 = xw h 1 := by rw [xw_zero, xw_succ, tw_zero_start]
  have hdiag : ∀ p', s(xw h 0, xw h 1) = s(xw h p', xw h (p'+1)) →
      xw h p' = xw h (p'+1) := by
    intro p' hE
    rw [Sym2.eq_iff] at hE
    rcases hE with ⟨a, b⟩ | ⟨a, b⟩ <;> omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p
    rcases p with _ | q
    · rw [xw_zero]; omega
    · rw [xw_succ]; rcases tw_lt (h+1) q with h1 | h1 <;> omega
  · show xw h (tl (h+1) + 1) = xw h 0
    rw [xw_succ, xw_zero, tw_ge (h+1) _ le_rfl]
  · intro p p' hp hp' hne hE
    rcases hE with ⟨h1, h2⟩ | hE
    · exact hne ((hloop p hp h1).trans (hloop p' hp' h2).symm)
    · rcases p with _ | q
      · exact hne (hloop p' hp' (hdiag p' hE)).symm
      rcases p' with _ | q'
      · exact hne (hloop (q+1) hp (hdiag (q+1) hE.symm))
      simp only [xw_succ] at hE
      have := tw_inj (h+1) q q' (by omega) (by omega) hE
      omega
  · have hz := tw_zero_count (h+1)
    rw [Finset.card_filter] at hz ⊢
    show ∑ p ∈ range (tl (h+1) + 1), (if xw h p = 0 then 1 else 0) = h/2 + 1
    rw [Finset.sum_range_succ']
    simp only [xw_succ, xw_zero, hz]
    simp

/-! ## Realizing the degree condition by a closed word -/

/-! ## Graphs on `range N` as edge sets, degrees as indicator sums -/

noncomputable def dg (N : ℕ) (P : Sym2 ℕ → Prop) (u : ℕ) : ℕ := by
  classical exact ∑ w ∈ range N, if P s(u, w) then 1 else 0

noncomputable def gdeg (N : ℕ) (E : Finset (Sym2 ℕ)) (u : ℕ) : ℕ := dg N (· ∈ E) u

def allE (N : ℕ) : Finset (Sym2 ℕ) :=
  ((range N ×ˢ range N).filter (fun p => p.1 ≠ p.2)).image (fun p => s(p.1, p.2))

theorem mk_mem_allE {N a b : ℕ} : s(a, b) ∈ allE N ↔ a < N ∧ b < N ∧ a ≠ b := by
  unfold allE
  rw [mem_image]
  constructor
  · rintro ⟨⟨x, y⟩, hp, he⟩
    simp only [mem_filter, mem_product, mem_range] at hp
    rw [Sym2.eq_iff] at he
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · rintro ⟨ha, hb, hab⟩
    exact ⟨(a, b), by simp [ha, hb, hab], rfl⟩

theorem dg_congr (N : ℕ) (P Q : Sym2 ℕ → Prop) (h : ∀ e, P e ↔ Q e) (u : ℕ) :
    dg N P u = dg N Q u := by
  have : P = Q := funext fun e => propext (h e)
  rw [this]

theorem dg_mono (N : ℕ) (P Q : Sym2 ℕ → Prop) (h : ∀ e, P e → Q e) (u : ℕ) :
    dg N P u ≤ dg N Q u := by
  unfold dg
  apply Finset.sum_le_sum
  intro w _
  by_cases hP : P s(u, w)
  · rw [if_pos hP, if_pos (h _ hP)]
  · rw [if_neg hP]; exact Nat.zero_le _

theorem dg_add4 (N : ℕ) (P Q P' Q' : Sym2 ℕ → Prop)
    (h : ∀ e, (P e → ¬ Q e) ∧ (P' e → ¬ Q' e) ∧ ((P e ∨ Q e) ↔ (P' e ∨ Q' e))) (u : ℕ) :
    dg N P u + dg N Q u = dg N P' u + dg N Q' u := by
  unfold dg
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  obtain ⟨h1, h2, h3⟩ := h s(u, w)
  by_cases a : P s(u, w) <;> by_cases b : Q s(u, w) <;> by_cases c : P' s(u, w) <;>
    by_cases d : Q' s(u, w) <;> simp only [a, b, c, d, if_true, if_false] <;> tauto

theorem dg_false (N u : ℕ) : dg N (fun _ => False) u = 0 := by
  unfold dg; simp

theorem dg_single (N a b u : ℕ) (hab : a ≠ b) (ha : a < N) (hb : b < N) :
    dg N (· = s(a, b)) u = if u = a ∨ u = b then 1 else 0 := by
  unfold dg
  by_cases hua : u = a
  · subst hua
    rw [if_pos (Or.inl rfl)]
    rw [Finset.sum_eq_single b]
    · simp
    · intro w _ hw
      rw [if_neg]
      intro he
      rw [Sym2.eq_iff] at he
      omega
    · intro hb'; exact absurd (mem_range.mpr hb) hb'
  · by_cases hub : u = b
    · subst hub
      rw [if_pos (Or.inr rfl)]
      rw [Finset.sum_eq_single a]
      · rw [if_pos (Sym2.eq_swap)]
      · intro w _ hw
        rw [if_neg]
        intro he
        rw [Sym2.eq_iff] at he
        omega
      · intro ha'; exact absurd (mem_range.mpr ha) ha'
    · rw [if_neg (by tauto)]
      apply Finset.sum_eq_zero
      intro w _
      rw [if_neg]
      intro he
      rw [Sym2.eq_iff] at he
      omega

theorem gdeg_empty (N u : ℕ) : gdeg N ∅ u = 0 := by
  unfold gdeg
  rw [dg_congr N _ (fun _ => False) (by simp)]
  exact dg_false N u

theorem gdeg_single (N a b u : ℕ) (hab : a ≠ b) (ha : a < N) (hb : b < N) :
    gdeg N {s(a, b)} u = if u = a ∨ u = b then 1 else 0 := by
  unfold gdeg
  rw [dg_congr N _ (· = s(a, b)) (by simp)]
  exact dg_single N a b u hab ha hb

theorem gdeg_pair (N a b c e u : ℕ) (hab : a ≠ b) (ha : a < N) (hb : b < N)
    (hce : c ≠ e) (hc : c < N) (he : e < N) (hne : s(a, b) ≠ s(c, e)) :
    gdeg N {s(a, b), s(c, e)} u =
      (if u = a ∨ u = b then 1 else 0) + (if u = c ∨ u = e then 1 else 0) := by
  unfold gdeg
  rw [← dg_single N a b u hab ha hb, ← dg_single N c e u hce hc he]
  have := dg_add4 N (· ∈ ({s(a, b), s(c, e)} : Finset (Sym2 ℕ))) (fun _ => False)
    (· = s(a, b)) (· = s(c, e)) (by
      intro x
      refine ⟨by simp, ?_, ?_⟩
      · rintro rfl; exact hne
      · simp) u
  rw [dg_false] at this
  omega

theorem gdeg_swap (N : ℕ) (E R A : Finset (Sym2 ℕ)) (hR : R ⊆ E) (hA : ∀ e ∈ A, e ∉ E) (u : ℕ) :
    gdeg N ((E \ R) ∪ A) u + gdeg N R u = gdeg N E u + gdeg N A u := by
  unfold gdeg
  apply dg_add4
  intro e
  refine ⟨?_, ?_, ?_⟩
  · intro h1 h2
    simp only [mem_union, mem_sdiff] at h1
    rcases h1 with ⟨_, h⟩ | h
    · exact h h2
    · exact hA e h (hR h2)
  · intro h1 h2; exact hA e h2 h1
  · simp only [mem_union, mem_sdiff]
    constructor
    · rintro ((⟨h, _⟩ | h) | h)
      · exact Or.inl h
      · exact Or.inr h
      · exact Or.inl (hR h)
    · rintro (h | h)
      · by_cases hr : e ∈ R
        · exact Or.inr hr
        · exact Or.inl (Or.inl ⟨h, hr⟩)
      · exact Or.inl (Or.inr h)

theorem swap_sub (N : ℕ) (E R A : Finset (Sym2 ℕ)) (hE : E ⊆ allE N) (hA : A ⊆ allE N) :
    (E \ R) ∪ A ⊆ allE N := by
  intro e he
  simp only [mem_union, mem_sdiff] at he
  rcases he with ⟨h, _⟩ | h
  · exact hE h
  · exact hA h

theorem sum_sym_even (f : ℕ → ℕ → ℕ) (hs : ∀ a b, f a b = f b a) (hd : ∀ a, f a a = 0) :
    ∀ N, (∑ v ∈ range N, ∑ u ∈ range N, f v u) % 2 = 0 := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    simp only [Finset.sum_range_succ]
    rw [Finset.sum_add_distrib]
    have : ∑ x ∈ range N, f x N = ∑ x ∈ range N, f N x :=
      Finset.sum_congr rfl (fun x _ => hs x N)
    rw [this, hd N]
    omega

theorem dg_sum_even (N : ℕ) (P : Sym2 ℕ → Prop) (hP : ∀ a, ¬ P s(a, a)) :
    (∑ v ∈ range N, dg N P v) % 2 = 0 := by
  classical
  unfold dg
  exact sum_sym_even (fun v u => if P s(v, u) then 1 else 0)
    (by intro a b; simp only [Sym2.eq_swap])
    (by intro a; simp only [if_neg (hP a)]) N

theorem gdeg_sum_even (N : ℕ) (E : Finset (Sym2 ℕ)) (hE : E ⊆ allE N) :
    (∑ v ∈ range N, gdeg N E v) % 2 = 0 :=
  dg_sum_even N (· ∈ E) (fun a h => by have := mk_mem_allE.mp (hE h); omega)

/-- If every neighbour of `i` other than `x` is a neighbour of `x`, then `gdeg i ≤ gdeg x`. -/
theorem dg_le_of_nb (N : ℕ) (P : Sym2 ℕ → Prop) (hdiag : ∀ a, ¬ P s(a, a))
    (hN : ∀ a b, P s(a, b) → a < N ∧ b < N) (i x : ℕ) (hix : i ≠ x)
    (h : ∀ u, P s(i, u) → u = x ∨ P s(x, u)) : dg N P i ≤ dg N P x := by
  classical
  unfold dg
  by_cases hc : P s(i, x)
  · have hN' := hN i x hc
    have e1 : ∑ w ∈ range N, (if w = i then 1 else 0) = 1 := by
      rw [Finset.sum_ite_eq']; simp [hN'.1]
    have e2 : ∑ w ∈ range N, (if w = x then 1 else 0) = 1 := by
      rw [Finset.sum_ite_eq']; simp [hN'.2]
    have key : ∑ w ∈ range N, ((if P s(i, w) then 1 else 0) + (if w = i then 1 else 0)) ≤
        ∑ w ∈ range N, ((if P s(x, w) then 1 else 0) + (if w = x then 1 else 0)) := by
      apply Finset.sum_le_sum
      intro w _
      by_cases hwi : w = i
      · subst hwi
        have : P s(x, w) := by rw [Sym2.eq_swap]; exact hc
        simp [this, hdiag w, hix]
      · by_cases hwx : w = x
        · subst hwx
          simp [hc, hdiag w, hwi]
        · rw [if_neg hwi, if_neg hwx]
          by_cases hw : P s(i, w)
          · rcases h w hw with h' | h'
            · exact absurd h' hwx
            · simp [hw, h']
          · simp [hw]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, e1, e2] at key
    omega
  · apply Finset.sum_le_sum
    intro w _
    by_cases hw : P s(i, w)
    · rcases h w hw with h' | h'
      · subst h'; exact absurd hw hc
      · simp [hw, h']
    · simp [hw]

theorem gdeg_le_of_nb (N : ℕ) (E : Finset (Sym2 ℕ)) (hE : E ⊆ allE N) (i x : ℕ) (hix : i ≠ x)
    (h : ∀ u, s(i, u) ∈ E → u = x ∨ s(x, u) ∈ E) : gdeg N E i ≤ gdeg N E x :=
  dg_le_of_nb N (· ∈ E) (fun a h => by have := mk_mem_allE.mp (hE h); omega)
    (fun a b h => by have := mk_mem_allE.mp (hE h); omega) i x hix h


open scoped Classical in
theorem dg_split (N N' : ℕ) (hN : N' ≤ N) (P : Sym2 ℕ → Prop) (u : ℕ) :
    dg N P u = dg N' P u + ∑ w ∈ range N \ range N', (if P s(u, w) then 1 else 0) := by
  classical
  unfold dg
  rw [← Finset.sum_sdiff (range_subset_range.mpr hN)]
  omega

theorem dg_clique (r : ℕ) (P : Sym2 ℕ → Prop) (hdiag : ∀ a, ¬ P s(a, a))
    (hcl : ∀ i j, i ≤ r → j ≤ r → i ≠ j → P s(i, j)) (i : ℕ) (hi : i ≤ r) :
    dg (r+1) P i = r := by
  classical
  unfold dg
  have : ∀ w ∈ range (r+1), (if P s(i, w) then 1 else 0) = 1 - (if w = i then 1 else 0) := by
    intro w hw
    rw [mem_range] at hw
    by_cases h : w = i
    · subst h; simp [hdiag w]
    · rw [if_pos (hcl i w hi (by omega) (Ne.symm h)), if_neg h]
  rw [Finset.sum_congr rfl this]
  have h2 : ∀ w ∈ range (r+1), (if w = i then 1 else 0) ≤ 1 := by
    intro w _; split_ifs <;> omega
  rw [Finset.sum_tsub_distrib _ h2, Finset.sum_ite_eq']
  simp [hi]

theorem dg_full (r : ℕ) (P : Sym2 ℕ → Prop) (k : ℕ) (h : ∀ i, i ≤ r → P s(k, i)) :
    dg (r+1) P k = r + 1 := by
  classical
  unfold dg
  rw [Finset.sum_congr rfl (fun i hi => if_pos (h i (by rw [mem_range] at hi; omega)))]
  simp

theorem dg_low (N r : ℕ) (hr : r + 1 ≤ N) (P : Sym2 ℕ → Prop) (k : ℕ)
    (h : ∀ w, P s(k, w) → w ≤ r) : dg N P k = dg (r+1) P k := by
  classical
  rw [dg_split N (r+1) hr P k]
  simp only [add_eq_left]
  apply Finset.sum_eq_zero
  intro w hw
  rw [mem_sdiff, mem_range, mem_range] at hw
  rw [if_neg]
  intro hp; have := h w hp; omega

theorem dg_double (N r : ℕ) (hr : r + 1 ≤ N) (P : Sym2 ℕ → Prop) :
    ∑ i ∈ range (r+1), dg N P i =
      ∑ i ∈ range (r+1), dg (r+1) P i + ∑ k ∈ range N \ range (r+1), dg (r+1) P k := by
  classical
  simp only [dg_split N (r+1) hr P]
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  unfold dg
  apply Finset.sum_congr rfl
  intro i _
  rw [Sym2.eq_swap]

theorem eg_sorted (N : ℕ) (d : ℕ → ℕ) (hanti : ∀ i j, i ≤ j → j < N → d j ≤ d i)
    (hev : ∀ i, d i % 2 = 0)
    (hC : ∀ r, r < N → ∑ i ∈ range (r+1), d i ≤
      (r+1)*r + ∑ i ∈ range N \ range (r+1), min (r+1) (d i)) :
    ∃ E ⊆ allE N, ∀ v, v < N → gdeg N E v = d v := by
  classical
  let cands := (allE N).powerset.filter (fun E => ∀ v ∈ range N, gdeg N E v ≤ d v)
  have hne : cands.Nonempty := ⟨∅, by simp [cands, gdeg_empty]⟩
  obtain ⟨E, hEc, hmax⟩ := cands.exists_max_image
    (fun E => toLex (fun i : Fin N => gdeg N E i.val)) hne
  simp only [cands, mem_filter, mem_powerset, mem_range] at hEc
  obtain ⟨hEA, hEd⟩ := hEc
  refine ⟨E, hEA, ?_⟩
  by_contra hno
  push_neg at hno
  have hex : ∃ v, v < N ∧ gdeg N E v < d v := by
    obtain ⟨v, hv, hne⟩ := hno
    exact ⟨v, hv, lt_of_le_of_ne (hEd v hv) hne⟩
  obtain ⟨r, ⟨hrN, hrd⟩, hrmin⟩ : ∃ r, (r < N ∧ gdeg N E r < d r) ∧
      ∀ i, i < r → ¬ (i < N ∧ gdeg N E i < d i) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => Nat.find_min hex hi⟩
  have hsat : ∀ i, i < r → gdeg N E i = d i := fun i hi => by
    have h1 := hrmin i hi
    have h2 := hEd i (by omega)
    omega
  have hEe : ∀ a b, s(a, b) ∈ E → a < N ∧ b < N ∧ a ≠ b := fun a b h => mk_mem_allE.mp (hEA h)
  have improve : ∀ E' : Finset (Sym2 ℕ), E' ⊆ allE N → (∀ v, v < N → gdeg N E' v ≤ d v) →
      (∀ i, i < r → gdeg N E' i = gdeg N E i) → gdeg N E r < gdeg N E' r → False := by
    intro E' h1 h2 h3 h4
    have hc : E' ∈ cands := by
      simp only [cands, mem_filter, mem_powerset, mem_range]
      exact ⟨h1, h2⟩
    have hle := hmax E' hc
    apply absurd hle
    rw [not_le]
    exact ⟨⟨r, hrN⟩, fun j hj => (h3 j.val hj).symm, h4⟩
  have move : ∀ (R A : Finset (Sym2 ℕ)) (a b : ℕ → ℕ), R ⊆ E → (∀ e ∈ A, e ∉ E) →
      A ⊆ allE N → (∀ v, gdeg N R v = a v) → (∀ v, gdeg N A v = b v) →
      (∀ v, v < N → gdeg N E v + b v ≤ d v + a v) → (∀ i, i < r → a i = b i) →
      a r < b r → False := by
    intro R A a b hR hA hA' ha hb h1 h2 h3
    have key := fun v => gdeg_swap N E R A hR hA v
    apply improve ((E \ R) ∪ A) (swap_sub N E R A hEA hA')
    · intro v hv; have := key v; rw [ha, hb] at this; have := h1 v hv; omega
    · intro i hi; have := key i; rw [ha, hb] at this; have := h2 i hi; omega
    · have := key r; rw [ha, hb] at this; omega
  -- Step 0: deficient vertices are adjacent to `r`
  have S0 : ∀ k, k < N → k ≠ r → gdeg N E k < d k → s(r, k) ∈ E := by
    intro k hk hkr hkd
    by_contra hin
    have hkr' : ¬ k < r := fun h => by have := hsat k h; omega
    apply move ∅ {s(r, k)} (fun _ => 0) (fun v => if v = r ∨ v = k then 1 else 0)
      (empty_subset _) (by simpa using hin)
      (by simp only [singleton_subset_iff, mk_mem_allE]; omega)
      (fun v => gdeg_empty N v) (fun v => gdeg_single N r k v (Ne.symm hkr) hrN hk)
    · intro v hv
      have h0 := hEd v hv
      by_cases hvr : v = r
      · subst hvr; split_ifs <;> omega
      · by_cases hvk : v = k
        · subst hvk; split_ifs <;> omega
        · split_ifs <;> omega
    · intro i hi ; split_ifs <;> omega
    · split_ifs <;> omega
  -- Step U: a saturated earlier vertex has a neighbour outside the closed neighbourhood of `r`
  have SU : ∀ i, i < r → ∃ u, s(i, u) ∈ E ∧ u ≠ r ∧ s(r, u) ∉ E := by
    intro i hi
    by_contra hno'
    push_neg at hno'
    have := gdeg_le_of_nb N E hEA i r (by omega)
      (fun u hu => (em (u = r)).imp id (fun h => hno' u hu h))
    have h1 := hsat i hi
    have h2 := hanti i r (le_of_lt hi) hrN
    omega
  -- Step 1: `r` is adjacent to every earlier vertex
  have S1 : ∀ i, i < r → s(r, i) ∈ E := by
    intro i hi
    by_contra hin
    obtain ⟨u, hu1, hu2, hu3⟩ := SU i hi
    obtain ⟨hiN, huN, hiu⟩ := hEe i u hu1
    have hin' : s(i, r) ∉ E := by rwa [Sym2.eq_swap]
    have hu3' : s(u, r) ∉ E := by rwa [Sym2.eq_swap]
    have hir : i ≠ r := by omega
    by_cases h2 : gdeg N E r + 2 ≤ d r
    · apply move {s(i, u)} {s(u, r), s(i, r)} (fun v => if v = i ∨ v = u then 1 else 0)
        (fun v => (if v = u ∨ v = r then 1 else 0) + (if v = i ∨ v = r then 1 else 0))
        (by simpa using hu1)
        (by
          intro e he; simp only [mem_insert, mem_singleton] at he
          rcases he with rfl | rfl <;> assumption)
        (by
          intro e he; simp only [mem_insert, mem_singleton] at he
          rcases he with rfl | rfl <;> rw [mk_mem_allE] <;> omega)
        (fun v => gdeg_single N i u v hiu hiN huN)
        (fun v => gdeg_pair N u r i r v hu2 huN hrN hir hiN hrN
          (by rw [Ne, Sym2.eq_iff]; omega))
      · intro v hv; have h0 := hEd v hv
        by_cases hvr : v = r
        · subst hvr; split_ifs <;> omega
        · split_ifs <;> omega
      · intro j hj ; split_ifs <;> omega
      · split_ifs <;> omega
    · obtain ⟨k, hk, hkr, hkd⟩ : ∃ k, k < N ∧ k ≠ r ∧ gdeg N E k < d k := by
        by_contra hno'
        push_neg at hno'
        have hall : ∀ k ∈ (range N).erase r, gdeg N E k = d k := by
          intro k hk
          rw [mem_erase, mem_range] at hk
          exact le_antisymm (hEd k hk.2) (hno' k hk.2 hk.1)
        have hs := gdeg_sum_even N E hEA
        rw [← Finset.add_sum_erase _ _ (mem_range.mpr hrN), Finset.sum_congr rfl hall] at hs
        have hs2 : 2 ∣ ((range N).erase r).sum d :=
          Finset.dvd_sum (fun k _ => Nat.dvd_of_mod_eq_zero (hev k))
        have := hev r
        omega
      have hkr' : ¬ k < r := fun h => by have := hsat k h; omega
      have hrk := S0 k hk hkr hkd
      have huk : u ≠ k := fun h => hu3 (h ▸ hrk)
      apply move {s(i, u), s(r, k)} {s(u, r), s(i, r)}
        (fun v => (if v = i ∨ v = u then 1 else 0) + (if v = r ∨ v = k then 1 else 0))
        (fun v => (if v = u ∨ v = r then 1 else 0) + (if v = i ∨ v = r then 1 else 0))
        (by
          intro e he; simp only [mem_insert, mem_singleton] at he
          rcases he with rfl | rfl <;> assumption)
        (by
          intro e he; simp only [mem_insert, mem_singleton] at he
          rcases he with rfl | rfl <;> assumption)
        (by
          intro e he; simp only [mem_insert, mem_singleton] at he
          rcases he with rfl | rfl <;> rw [mk_mem_allE] <;> omega)
        (fun v => gdeg_pair N i u r k v hiu hiN huN (Ne.symm hkr) hrN hk
          (by rw [Ne, Sym2.eq_iff]; omega))
        (fun v => gdeg_pair N u r i r v hu2 huN hrN hir hiN hrN
          (by rw [Ne, Sym2.eq_iff]; omega))
      · intro v hv; have h0 := hEd v hv
        by_cases hvr : v = r
        · subst hvr; split_ifs <;> omega
        · split_ifs <;> omega
      · intro j hj ; split_ifs <;> omega
      · split_ifs <;> omega
  have SU' : ∀ i, i < r → ∃ u, s(i, u) ∈ E ∧ r < u ∧ u < N ∧ s(r, u) ∉ E := by
    intro i hi
    obtain ⟨u, hu1, hu2, hu3⟩ := SU i hi
    refine ⟨u, hu1, ?_, (hEe i u hu1).2.1, hu3⟩
    by_contra h
    have : u < r := by omega
    exact hu3 (S1 u this)
  -- the switching pattern
  have SP : ∀ i k w, i < r → k ≠ r → k ≠ i → s(i, k) ∉ E → s(k, w) ∈ E → r < w → False := by
    intro i k w hi hkr hki hik hkw hw
    obtain ⟨u, hu1, hu2, hu3, hu4⟩ := SU' i hi
    obtain ⟨hkN, hwN, hkw'⟩ := hEe k w hkw
    obtain ⟨hiN, _, hiu⟩ := hEe i u hu1
    have hku : k ≠ u := fun h => hik (h ▸ hu1)
    apply move {s(i, u), s(k, w)} {s(i, k), s(r, u)}
      (fun v => (if v = i ∨ v = u then 1 else 0) + (if v = k ∨ v = w then 1 else 0))
      (fun v => (if v = i ∨ v = k then 1 else 0) + (if v = r ∨ v = u then 1 else 0))
      (by
        intro e he; simp only [mem_insert, mem_singleton] at he
        rcases he with rfl | rfl <;> assumption)
      (by
        intro e he; simp only [mem_insert, mem_singleton] at he
        rcases he with rfl | rfl <;> assumption)
      (by
        intro e he; simp only [mem_insert, mem_singleton] at he
        rcases he with rfl | rfl <;> rw [mk_mem_allE] <;> omega)
      (fun v => gdeg_pair N i u k w v hiu hiN hu3 hkw' hkN hwN
        (by rw [Ne, Sym2.eq_iff]; omega))
      (fun v => gdeg_pair N i k r u v (Ne.symm hki) hiN hkN (by omega) hrN hu3
        (by rw [Ne, Sym2.eq_iff]; omega))
    · intro v hv; have h0 := hEd v hv
      by_cases hvr : v = r
      · subst hvr; split_ifs <;> omega
      · split_ifs <;> omega
    · intro j hj ; split_ifs <;> omega
    · split_ifs <;> omega
  have S2 : ∀ i j, i ≤ r → j ≤ r → i ≠ j → s(i, j) ∈ E := by
    intro i j hi hj hij
    rcases Nat.lt_or_ge i r with hi' | hi'
    · rcases Nat.lt_or_ge j r with hj' | hj'
      · by_contra hin
        obtain ⟨w, hw1, hw2, _, _⟩ := SU' j hj'
        exact SP i j w hi' (by omega) (Ne.symm hij) hin hw1 hw2
      · have : j = r := by omega
        rw [this, Sym2.eq_swap]; exact S1 i hi'
    · have : i = r := by omega
      rw [this]; exact S1 j (by omega)
  have S3 : ∀ k, r < k → k < N → gdeg N E k < d k → ∀ i, i ≤ r → s(i, k) ∈ E := by
    intro k hrk hk hkd i hi
    rcases Nat.lt_or_ge i r with hi' | hi'
    · by_contra hin
      obtain ⟨u, hu1, hu2, hu3, hu4⟩ := SU' i hi'
      obtain ⟨hiN, _, hiu⟩ := hEe i u hu1
      have hrk' := S0 k hk (by omega) hkd
      have huk : u ≠ k := fun h => hu4 (h ▸ hrk')
      apply move {s(i, u)} {s(i, k), s(r, u)} (fun v => if v = i ∨ v = u then 1 else 0)
        (fun v => (if v = i ∨ v = k then 1 else 0) + (if v = r ∨ v = u then 1 else 0))
        (by simpa using hu1)
        (by
          intro e he; simp only [mem_insert, mem_singleton] at he
          rcases he with rfl | rfl <;> assumption)
        (by
          intro e he; simp only [mem_insert, mem_singleton] at he
          rcases he with rfl | rfl <;> rw [mk_mem_allE] <;> omega)
        (fun v => gdeg_single N i u v hiu hiN hu3)
        (fun v => gdeg_pair N i k r u v (by omega) hiN hk (by omega) hrN hu3
          (by rw [Ne, Sym2.eq_iff]; omega))
      · intro v hv; have h0 := hEd v hv
        by_cases hvr : v = r
        · subst hvr; split_ifs <;> omega
        · by_cases hvk : v = k
          · subst hvk; split_ifs <;> omega
          · split_ifs <;> omega
      · intro j hj ; split_ifs <;> omega
      · split_ifs <;> omega
    · have : i = r := by omega
      rw [this]; exact S0 k hk (by omega) hkd
  have S4 : ∀ k, r < k → k < N → (∀ i, i ≤ r → s(i, k) ∈ E) ∨ (∀ w, s(k, w) ∈ E → w ≤ r) := by
    intro k hrk hk
    by_contra hno'
    push_neg at hno'
    obtain ⟨⟨i, hi, hik⟩, ⟨w, hkw, hw⟩⟩ := hno'
    obtain ⟨_, hwN, hkw'⟩ := hEe k w hkw
    rcases Nat.lt_or_ge i r with hi' | hi'
    · exact SP i k w hi' (by omega) (by omega) hik hkw hw
    · have hir : i = r := by omega
      rw [hir, Sym2.eq_swap] at hik
      apply move {s(k, w)} {s(k, r)} (fun v => if v = k ∨ v = w then 1 else 0)
        (fun v => if v = k ∨ v = r then 1 else 0)
        (by simpa using hkw) (by simpa using hik)
        (by simp only [singleton_subset_iff, mk_mem_allE]; omega)
        (fun v => gdeg_single N k w v hkw' hk hwN)
        (fun v => gdeg_single N k r v (by omega) hk hrN)
      · intro v hv; have h0 := hEd v hv
        by_cases hvr : v = r
        · subst hvr; split_ifs <;> omega
        · split_ifs <;> omega
      · intro j hj ; split_ifs <;> omega
      · split_ifs <;> omega
  have S5 : ∀ k, r < k → k < N → min (r+1) (d k) ≤ dg (r+1) (· ∈ E) k := by
    intro k hrk hk
    by_cases hall : ∀ i, i ≤ r → s(i, k) ∈ E
    · rw [dg_full r (· ∈ E) k (fun i hi => by rw [Sym2.eq_swap]; exact hall i hi)]
      omega
    · have hkd : gdeg N E k = d k := by
        by_contra hne'
        exact hall (S3 k hrk hk (lt_of_le_of_ne (hEd k hk) hne'))
      have hnb := (S4 k hrk hk).resolve_left hall
      have := dg_low N r (by omega) (· ∈ E) k hnb
      unfold gdeg at hkd
      omega
  -- final count
  have hT : ∑ i ∈ range (r+1), gdeg N E i < ∑ i ∈ range (r+1), d i := by
    apply Finset.sum_lt_sum
    · intro i hi; exact hEd i (by rw [mem_range] at hi; omega)
    · exact ⟨r, by simp, hrd⟩
  have hD := dg_double N r (by omega) (· ∈ E)
  have hcl : ∑ i ∈ range (r+1), dg (r+1) (· ∈ E) i = (r+1) * r := by
    rw [Finset.sum_congr rfl (fun i hi => dg_clique r (· ∈ E)
      (fun a h => by have := hEe a a h; omega) S2 i (by rw [mem_range] at hi; omega))]
    simp
  have hout : ∑ k ∈ range N \ range (r+1), min (r+1) (d k) ≤
      ∑ k ∈ range N \ range (r+1), dg (r+1) (· ∈ E) k := by
    apply Finset.sum_le_sum
    intro k hk
    rw [mem_sdiff, mem_range, mem_range] at hk
    exact S5 k (by omega) hk.1
  have := hC r hrN
  unfold gdeg at hT
  omega

/-! ## Closed words and their edge lists -/

def pe : List ℕ → List (Sym2 ℕ)
  | [] => []
  | [_] => []
  | a :: b :: t => s(a, b) :: pe (b :: t)

def ce : List ℕ → List (Sym2 ℕ)
  | [] => []
  | x :: t => pe (x :: t ++ [x])

def lst : ℕ → List ℕ → ℕ
  | a, [] => a
  | _, b :: t => lst b t

theorem pe_cc (a b : ℕ) (t : List ℕ) : pe (a :: b :: t) = s(a, b) :: pe (b :: t) := rfl

theorem pe_split (A : List ℕ) (x : ℕ) (B : List ℕ) :
    pe (A ++ x :: B) = pe (A ++ [x]) ++ pe (x :: B) := by
  induction A with
  | nil => simp [pe]
  | cons a A ih =>
    cases A with
    | nil => simp [pe]
    | cons a' A' =>
      simp only [List.cons_append] at ih ⊢
      rw [pe_cc, pe_cc, ih]
      simp

theorem pe_snoc (a : ℕ) (t : List ℕ) (w : ℕ) :
    pe (a :: t ++ [w]) = pe (a :: t) ++ [s(lst a t, w)] := by
  induction t generalizing a with
  | nil => rfl
  | cons b t ih =>
    show s(a, b) :: pe (b :: t ++ [w]) = s(a, b) :: pe (b :: t) ++ [s(lst b t, w)]
    rw [ih]; rfl

theorem lst_snoc (a : ℕ) (t : List ℕ) (z : ℕ) : lst a (t ++ [z]) = z := by
  induction t generalizing a with
  | nil => rfl
  | cons b t ih => exact ih b

theorem lst_mem (a : ℕ) (t : List ℕ) : lst a t ∈ a :: t := by
  induction t generalizing a with
  | nil => simp [lst]
  | cons b t ih => exact List.mem_cons_of_mem _ (ih b)

theorem pe_mem : ∀ (p : List ℕ) (e : Sym2 ℕ), e ∈ pe p → ∀ v ∈ e, v ∈ p
  | [], e, he => by simp [pe] at he
  | [_], e, he => by simp [pe] at he
  | a :: b :: t, e, he => by
    intro v hv
    rw [pe_cc] at he
    rcases List.mem_cons.mp he with rfl | he'
    · rw [Sym2.mem_iff] at hv
      rcases hv with rfl | rfl <;> simp
    · exact List.mem_cons_of_mem _ (pe_mem (b :: t) e he' v hv)

theorem ce_mem (l : List ℕ) (e : Sym2 ℕ) (he : e ∈ ce l) (v : ℕ) (hv : v ∈ e) : v ∈ l := by
  cases l with
  | nil => simp [ce] at he
  | cons x t =>
    have := pe_mem _ e he v hv
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_singleton] at this ⊢
    tauto

theorem pe_map (τ : ℕ → ℕ) : ∀ p : List ℕ, pe (p.map τ) = (pe p).map (Sym2.map τ)
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by
    show s(τ a, τ b) :: pe ((b :: t).map τ) = _
    rw [pe_map τ (b :: t)]
    simp [pe_cc]

theorem ce_map (τ : ℕ → ℕ) (l : List ℕ) : ce (l.map τ) = (ce l).map (Sym2.map τ) := by
  cases l with
  | nil => rfl
  | cons x t =>
    show pe (τ x :: (t.map τ ++ [τ x])) = (pe (x :: (t ++ [x]))).map (Sym2.map τ)
    rw [← pe_map]
    simp

theorem ce_rot (a : List ℕ) (v : ℕ) (b : List ℕ) :
    (ce (a ++ v :: b)).Perm (ce (v :: (b ++ a))) := by
  cases a with
  | nil => simp
  | cons x a' =>
    have h1 : ce (x :: a' ++ v :: b) = pe (x :: a' ++ [v]) ++ pe (v :: (b ++ [x])) := by
      show pe (x :: (a' ++ v :: b) ++ [x]) = _
      have : x :: (a' ++ v :: b) ++ [x] = (x :: a') ++ v :: (b ++ [x]) := by simp
      rw [this, pe_split]
    have h2 : ce (v :: (b ++ x :: a')) = pe (v :: b ++ [x]) ++ pe (x :: (a' ++ [v])) := by
      show pe (v :: (b ++ x :: a') ++ [v]) = _
      have : v :: (b ++ x :: a') ++ [v] = (v :: b) ++ x :: (a' ++ [v]) := by simp
      rw [this, pe_split]
    rw [h1, h2]
    have e1 : pe (v :: (b ++ [x])) = pe (v :: b ++ [x]) := rfl
    have e2 : pe (x :: a' ++ [v]) = pe (x :: (a' ++ [v])) := rfl
    rw [e1, e2]
    exact List.perm_append_comm

theorem ce_splice (v : ℕ) (s t : List ℕ) :
    ce (v :: (s ++ v :: t)) = ce (v :: s) ++ ce (v :: t) := by
  show pe (v :: (s ++ v :: t) ++ [v]) = pe (v :: s ++ [v]) ++ pe (v :: t ++ [v])
  have : v :: (s ++ v :: t) ++ [v] = (v :: s) ++ v :: (t ++ [v]) := by simp
  rw [this, pe_split]
  rfl

theorem ce_ne_nil (l : List ℕ) (hl : l ≠ []) : ce l ≠ [] := by
  cases l with
  | nil => exact absurd rfl hl
  | cons x t =>
    show pe (x :: (t ++ [x])) ≠ []
    cases t with
    | nil => simp [pe]
    | cons y t => simp [pe]

/-- A closed trail: nonempty, distinct steps, no loops. -/
def CT (l : List ℕ) : Prop := l ≠ [] ∧ (ce l).Nodup ∧ ∀ e ∈ ce l, ¬ e.IsDiag

def VD (U U' : List ℕ) : Prop := ∀ v ∈ U, v ∉ U'

theorem splice (l1 l2 : List ℕ) (v : ℕ) (h1 : CT l1) (h2 : CT l2) (hv1 : v ∈ l1) (hv2 : v ∈ l2)
    (hd : ∀ e ∈ ce l1, e ∉ ce l2) :
    ∃ l, CT l ∧ (∀ u, l.count u = l1.count u + l2.count u) ∧
      (∀ e, e ∈ ce l ↔ e ∈ ce l1 ∨ e ∈ ce l2) ∧ (∀ u, u ∈ l ↔ u ∈ l1 ∨ u ∈ l2) := by
  obtain ⟨a1, b1, rfl⟩ := List.append_of_mem hv1
  obtain ⟨a2, b2, rfl⟩ := List.append_of_mem hv2
  have hce := ce_splice v (b1 ++ a1) (b2 ++ a2)
  have hperm : (ce (v :: (b1 ++ a1 ++ v :: (b2 ++ a2)))).Perm
      (ce (a1 ++ v :: b1) ++ ce (a2 ++ v :: b2)) := by
    rw [hce]; exact List.Perm.append (ce_rot a1 v b1).symm (ce_rot a2 v b2).symm
  refine ⟨v :: (b1 ++ a1 ++ v :: (b2 ++ a2)), ⟨by simp, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [hperm.nodup_iff, List.nodup_append]
    exact ⟨h1.2.1, h2.2.1, fun a ha b hb hab => hd a ha (hab ▸ hb)⟩
  · intro e he
    rcases List.mem_append.mp (hperm.subset he) with h | h
    · exact h1.2.2 e h
    · exact h2.2.2 e h
  · intro u
    simp only [List.count_cons, List.count_append]
    omega
  · intro e
    rw [hperm.mem_iff, List.mem_append]
  · intro u
    simp only [List.mem_cons, List.mem_append]
    tauto

theorem join (l1 l2 : List ℕ) (h1 : CT l1) (h2 : CT l2) (hd : VD l1 l2) : CT (l1 ++ l2) := by
  obtain ⟨x, s, rfl⟩ := List.exists_cons_of_ne_nil h1.1
  obtain ⟨y, t, rfl⟩ := List.exists_cons_of_ne_nil h2.1
  have c1 : ce (x :: s) = pe (x :: s) ++ [s(lst x s, x)] := pe_snoc x s x
  have c2 : ce (y :: t) = pe (y :: t) ++ [s(lst y t, y)] := pe_snoc y t y
  have cj : ce (x :: s ++ y :: t) =
      (pe (x :: s) ++ [s(lst x s, y)]) ++ (pe (y :: t) ++ [s(lst y t, x)]) := by
    show pe (x :: (s ++ y :: t) ++ [x]) = _
    have : x :: (s ++ y :: t) ++ [x] = (x :: s) ++ y :: (t ++ [x]) := by simp
    rw [this, pe_split, pe_snoc x s y]
    have e2 : pe (y :: (t ++ [x])) = pe (y :: t ++ [x]) := rfl
    rw [e2, pe_snoc y t x]
  have hz1 := lst_mem x s
  have hz2 := lst_mem y t
  have hx : x ∈ x :: s := List.mem_cons_self
  have hy : y ∈ y :: t := List.mem_cons_self
  have n1 := h1.2.1
  have n2 := h2.2.1
  rw [c1, List.nodup_append] at n1
  rw [c2, List.nodup_append] at n2
  have d1 := h1.2.2
  have d2 := h2.2.2
  rw [c1] at d1
  rw [c2] at d2
  have hP1 : ∀ e ∈ pe (x :: s), ∀ v ∈ e, v ∈ x :: s := pe_mem _
  have hP2 : ∀ e ∈ pe (y :: t), ∀ v ∈ e, v ∈ y :: t := pe_mem _
  refine ⟨by simp, ?_, ?_⟩
  · rw [cj, List.nodup_append, List.nodup_append, List.nodup_append]
    refine ⟨⟨n1.1, by simp, ?_⟩, ⟨n2.1, by simp, ?_⟩, ?_⟩
    · intro a ha b hb hab
      rw [List.mem_singleton] at hb
      subst hb; subst hab
      exact hd y (hP1 _ ha y (Sym2.mem_mk_right _ _)) hy
    · intro a ha b hb hab
      rw [List.mem_singleton] at hb
      subst hb; subst hab
      exact hd x hx (hP2 _ ha x (Sym2.mem_mk_right _ _))
    · intro a ha b hb hab
      subst hab
      rcases List.mem_append.mp ha with ha | ha <;> rcases List.mem_append.mp hb with hb | hb
      · induction a using Sym2.ind with
        | h p q => exact hd p (hP1 _ ha p (Sym2.mem_mk_left _ _)) (hP2 _ hb p (Sym2.mem_mk_left _ _))
      · rw [List.mem_singleton] at hb; subst hb
        exact hd _ (hP1 _ ha _ (Sym2.mem_mk_left _ _)) hz2
      · rw [List.mem_singleton] at ha; subst ha
        exact hd (lst x s) hz1 (hP2 _ hb _ (Sym2.mem_mk_left _ _))
      · rw [List.mem_singleton] at ha hb
        rw [ha, Sym2.eq_iff] at hb
        rcases hb with ⟨h, _⟩ | ⟨h, _⟩
        · exact hd _ hz1 (h ▸ hz2)
        · exact d1 s(lst x s, x) (by simp) (by rw [Sym2.mk_isDiag_iff]; exact h)
  · rw [cj]
    intro e he
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with (he | rfl) | (he | rfl)
    · exact d1 e (List.mem_append_left _ he)
    · rw [Sym2.mk_isDiag_iff]
      intro h; exact hd _ hz1 (h ▸ hy)
    · exact d2 e (List.mem_append_left _ he)
    · rw [Sym2.mk_isDiag_iff]
      intro h; exact hd _ hx (h ▸ hz2)

theorem ins : ∀ (F : List (List ℕ)) (l : List ℕ), F.Pairwise VD → (∀ U ∈ F, CT U) → CT l →
    (∀ U ∈ F, ∀ e ∈ ce l, e ∉ ce U) →
    ∃ F' : List (List ℕ), F'.Pairwise VD ∧ (∀ U ∈ F', CT U) ∧
      (∀ U ∈ F', ∀ e ∈ ce U, e ∈ ce l ∨ ∃ U' ∈ F, e ∈ ce U') ∧
      (∀ U ∈ F', ∀ v ∈ U, v ∈ l ∨ ∃ U' ∈ F, v ∈ U') ∧
      ∀ u, (F'.map (List.count u)).sum = l.count u + (F.map (List.count u)).sum
  | [], l, _, _, hl, _ => by
    refine ⟨[l], by simp, by simpa using hl, ?_, ?_, ?_⟩
    · intro U hU e he; simp at hU; subst hU; exact Or.inl he
    · intro U hU v hv; simp at hU; subst hU; exact Or.inl hv
    · intro u; simp
  | U :: F, l, hP, hF, hl, hd => by
    rw [List.pairwise_cons] at hP
    obtain ⟨hUF, hPF⟩ := hP
    have hU : CT U := hF U List.mem_cons_self
    have hF' : ∀ U' ∈ F, CT U' := fun U' h => hF U' (List.mem_cons_of_mem _ h)
    by_cases hs : ∃ v ∈ l, v ∈ U
    · obtain ⟨v, hv1, hv2⟩ := hs
      obtain ⟨l', hl', hc, he, hm⟩ := splice l U v hl hU hv1 hv2 (hd U List.mem_cons_self)
      have hd' : ∀ U' ∈ F, ∀ e ∈ ce l', e ∉ ce U' := by
        intro U' hU' e he1 he2
        rcases (he e).mp he1 with h | h
        · exact hd U' (List.mem_cons_of_mem _ hU') e h he2
        · induction e using Sym2.ind with
          | h p q =>
            exact hUF U' hU' p (ce_mem U _ h p (Sym2.mem_mk_left _ _))
              (ce_mem U' _ he2 p (Sym2.mem_mk_left _ _))
      obtain ⟨F', h1, h2, h3, h4, h5⟩ := ins F l' hPF hF' hl' hd'
      refine ⟨F', h1, h2, ?_, ?_, ?_⟩
      · intro U' hU' e he'
        rcases h3 U' hU' e he' with h | ⟨U'', hU'', h⟩
        · rcases (he e).mp h with h | h
          · exact Or.inl h
          · exact Or.inr ⟨U, List.mem_cons_self, h⟩
        · exact Or.inr ⟨U'', List.mem_cons_of_mem _ hU'', h⟩
      · intro U' hU' w hw
        rcases h4 U' hU' w hw with h | ⟨U'', hU'', h⟩
        · rcases (hm w).mp h with h | h
          · exact Or.inl h
          · exact Or.inr ⟨U, List.mem_cons_self, h⟩
        · exact Or.inr ⟨U'', List.mem_cons_of_mem _ hU'', h⟩
      · intro u
        rw [h5 u, hc u]
        simp only [List.map_cons, List.sum_cons]
        omega
    · obtain ⟨F', h1, h2, h3, h4, h5⟩ :=
        ins F l hPF hF' hl (fun U' hU' => hd U' (List.mem_cons_of_mem _ hU'))
      refine ⟨U :: F', ?_, ?_, ?_, ?_, ?_⟩
      · rw [List.pairwise_cons]
        refine ⟨?_, h1⟩
        intro U' hU' w hw hw'
        rcases h4 U' hU' w hw' with h | ⟨U'', hU'', h⟩
        · exact hs ⟨w, h, hw⟩
        · exact hUF U'' hU'' w hw h
      · intro U' hU'
        rcases List.mem_cons.mp hU' with rfl | h
        · exact hU
        · exact h2 U' h
      · intro U' hU' e he'
        rcases List.mem_cons.mp hU' with rfl | h
        · exact Or.inr ⟨U', List.mem_cons_self, he'⟩
        · rcases h3 U' h e he' with h | ⟨U'', hU'', h⟩
          · exact Or.inl h
          · exact Or.inr ⟨U'', List.mem_cons_of_mem _ hU'', h⟩
      · intro U' hU' w hw
        rcases List.mem_cons.mp hU' with rfl | h
        · exact Or.inr ⟨U', List.mem_cons_self, hw⟩
        · rcases h4 U' h w hw with h | ⟨U'', hU'', h⟩
          · exact Or.inl h
          · exact Or.inr ⟨U'', List.mem_cons_of_mem _ hU'', h⟩
      · intro u
        simp only [List.map_cons, List.sum_cons]
        rw [h5 u]
        omega

theorem concat_all : ∀ F : List (List ℕ), F.Pairwise VD → (∀ U ∈ F, CT U) →
    ∃ w : List ℕ, (F ≠ [] → CT w) ∧ (∀ u, w.count u = (F.map (List.count u)).sum) ∧
      (∀ v ∈ w, ∃ U ∈ F, v ∈ U)
  | [], _, _ => ⟨[], by simp, by simp, by simp⟩
  | U :: F, hP, hF => by
    rw [List.pairwise_cons] at hP
    have hU : CT U := hF U List.mem_cons_self
    by_cases hF0 : F = []
    · subst hF0
      refine ⟨U, fun _ => hU, by simp, ?_⟩
      intro v hv; exact ⟨U, List.mem_cons_self, hv⟩
    · obtain ⟨w, h1, h2, h3⟩ := concat_all F hP.2 (fun U' h => hF U' (List.mem_cons_of_mem _ h))
      refine ⟨U ++ w, fun _ => ?_, ?_, ?_⟩
      · apply join U w hU (h1 hF0)
        intro v hv hv'
        obtain ⟨U', hU', h⟩ := h3 v hv'
        exact hP.1 U' hU' v hv h
      · intro u; simp [h2 u]
      · intro v hv
        rcases List.mem_append.mp hv with h | h
        · exact ⟨U, List.mem_cons_self, h⟩
        · obtain ⟨U', hU', h'⟩ := h3 v h
          exact ⟨U', List.mem_cons_of_mem _ hU', h'⟩


theorem dg_mono_at (N : ℕ) (P Q : Sym2 ℕ → Prop) (u : ℕ) (h : ∀ w, P s(u, w) → Q s(u, w)) :
    dg N P u ≤ dg N Q u := by
  unfold dg
  apply Finset.sum_le_sum
  intro w _
  by_cases hP : P s(u, w)
  · rw [if_pos hP, if_pos (h _ hP)]
  · rw [if_neg hP]; exact Nat.zero_le _

theorem dg_pe (N : ℕ) : ∀ (t : List ℕ) (a : ℕ), (∀ v ∈ a :: t, v < N) → (pe (a :: t)).Nodup →
    (∀ e ∈ pe (a :: t), ¬ e.IsDiag) → ∀ u,
    dg N (· ∈ pe (a :: t)) u + (if a = u then 1 else 0) + (if lst a t = u then 1 else 0) =
      2 * (a :: t).count u
  | [], a, _, _, _, u => by
    have : dg N (· ∈ pe [a]) u = 0 := by
      rw [dg_congr N _ (fun _ => False) (by simp [pe])]; exact dg_false N u
    rw [this]
    by_cases hau : a = u
    · subst hau; simp [lst]
    · simp [lst, hau, List.count_cons]
  | b :: t, a, hN, hnd, hdiag, u => by
    rw [pe_cc] at hnd hdiag ⊢
    rw [List.nodup_cons] at hnd
    have hab : a ≠ b := by
      have := hdiag s(a, b) List.mem_cons_self
      rwa [Sym2.mk_isDiag_iff] at this
    have ih := dg_pe N t b (fun v hv => hN v (List.mem_cons_of_mem _ hv)) hnd.2
      (fun e he => hdiag e (List.mem_cons_of_mem _ he)) u
    have hsplit := dg_add4 N (· ∈ s(a, b) :: pe (b :: t)) (fun _ => False)
      (· = s(a, b)) (· ∈ pe (b :: t)) (by
        intro e
        refine ⟨by simp, ?_, ?_⟩
        · rintro rfl; exact hnd.1
        · simp) u
    rw [dg_false, dg_single N a b u hab (hN a (by simp)) (hN b (by simp))] at hsplit
    show _ + _ + (if lst b t = u then 1 else 0) = _
    rw [List.count_cons]
    simp only [beq_iff_eq]
    split_ifs at hsplit ih ⊢ <;> omega

theorem dg_ce (N : ℕ) (l : List ℕ) (hN : ∀ v ∈ l, v < N) (hl : CT l) (u : ℕ) :
    dg N (· ∈ ce l) u = 2 * l.count u := by
  obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil hl.1
  have h := dg_pe N (t ++ [x]) x (by
      intro v hv
      apply hN
      simp only [List.mem_cons, List.mem_append, List.mem_singleton] at hv ⊢
      tauto) hl.2.1 hl.2.2 u
  rw [lst_snoc] at h
  have e : ce (x :: t) = pe (x :: (t ++ [x])) := rfl
  rw [e]
  have c1 : (x :: (t ++ [x])).count u = (x :: t).count u + (if x = u then 1 else 0) := by
    by_cases hxu : x = u
    · subst hxu; simp [List.count_cons]
    · simp [List.count_cons, hxu]
  rw [c1] at h
  omega

theorem trail_exists (N : ℕ) (E : Finset (Sym2 ℕ)) (hE : E ⊆ allE N)
    (hev : ∀ v, v < N → gdeg N E v % 2 = 0) (hne : E.Nonempty) :
    ∃ l, CT l ∧ (∀ e ∈ ce l, e ∈ E) ∧ ∀ v ∈ l, v < N := by
  have hEe : ∀ a b, s(a, b) ∈ E → a < N ∧ b < N ∧ a ≠ b := fun a b h => mk_mem_allE.mp (hE h)
  have hV : ∀ (t : List ℕ) (a : ℕ), t ≠ [] → (∀ e ∈ pe (a :: t), e ∈ E) →
      ∀ v ∈ a :: t, v < N := by
    intro t
    induction t with
    | nil => intro a h; exact absurd rfl h
    | cons b t ih =>
      intro a _ hsub v hv
      have hab := hEe a b (hsub _ (by rw [pe_cc]; exact List.mem_cons_self))
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hab.1
      · cases t with
        | nil =>
          rw [List.mem_singleton] at hv; subst hv; exact hab.2.1
        | cons c t' =>
          exact ih b (by simp)
            (fun e he => hsub e (by rw [pe_cc]; exact List.mem_cons_of_mem _ he)) v hv
  have step : ∀ (a : ℕ) (t : List ℕ), t ≠ [] → (pe (a :: t)).Nodup → (∀ e ∈ pe (a :: t), e ∈ E) →
      (∃ l, CT l ∧ (∀ e ∈ ce l, e ∈ E) ∧ ∀ v ∈ l, v < N) ∨
      ∃ w, (pe (a :: (t ++ [w]))).Nodup ∧ (∀ e ∈ pe (a :: (t ++ [w])), e ∈ E) ∧
        (pe (a :: (t ++ [w]))).length = (pe (a :: t)).length + 1 := by
    intro a t ht hnd hsub
    have hVt := hV t a ht hsub
    have hloop : ∀ e ∈ pe (a :: t), ¬ e.IsDiag := by
      intro e he
      induction e using Sym2.ind with
      | h p q => rw [Sym2.mk_isDiag_iff]; exact (hEe p q (hsub _ he)).2.2
    by_cases hcl : lst a t = a
    · left
      obtain ⟨t0, z, rfl⟩ := (List.eq_nil_or_concat t).resolve_left ht
      simp only [List.concat_eq_append] at hcl hnd hsub hloop hVt
      rw [lst_snoc] at hcl
      rw [hcl] at hnd hsub hloop hVt
      refine ⟨a :: t0, ⟨by simp, hnd, hloop⟩, hsub, fun v hv => hVt v ?_⟩
      simp only [List.mem_cons, List.mem_append, List.mem_singleton] at hv ⊢
      tauto
    · right
      have hpar := dg_pe N t a hVt hnd hloop (lst a t)
      rw [if_neg (Ne.symm hcl), if_pos rfl] at hpar
      have huN : lst a t < N := hVt _ (lst_mem a t)
      have hex : ∃ w, s(lst a t, w) ∈ E ∧ s(lst a t, w) ∉ pe (a :: t) := by
        by_contra hno
        push_neg at hno
        have h1 : gdeg N E (lst a t) ≤ dg N (· ∈ pe (a :: t)) (lst a t) :=
          dg_mono_at N _ _ _ hno
        have h2 : dg N (· ∈ pe (a :: t)) (lst a t) ≤ gdeg N E (lst a t) :=
          dg_mono_at N _ _ _ (fun w hw => hsub _ hw)
        have := hev _ huN
        omega
      obtain ⟨w, hw1, hw2⟩ := hex
      have e : pe (a :: (t ++ [w])) = pe (a :: t) ++ [s(lst a t, w)] := pe_snoc a t w
      refine ⟨w, ?_, ?_, ?_⟩
      · rw [e, List.nodup_append]
        refine ⟨hnd, by simp, ?_⟩
        intro x hx y hy hxy
        rw [List.mem_singleton] at hy
        subst hy; subst hxy
        exact hw2 hx
      · rw [e]
        intro e' he'
        rcases List.mem_append.mp he' with h | h
        · exact hsub _ h
        · rw [List.mem_singleton] at h; subst h; exact hw1
      · rw [e]; simp
  have claim : ∀ k (a : ℕ) (t : List ℕ), t ≠ [] → (pe (a :: t)).Nodup →
      (∀ e ∈ pe (a :: t), e ∈ E) → E.card ≤ (pe (a :: t)).length + k →
      ∃ l, CT l ∧ (∀ e ∈ ce l, e ∈ E) ∧ ∀ v ∈ l, v < N := by
    intro k
    induction k with
    | zero =>
      intro a t ht hnd hsub hk
      rcases step a t ht hnd hsub with h | ⟨w, h1, h2, h3⟩
      · exact h
      · exfalso
        have : (pe (a :: (t ++ [w]))).length ≤ E.card := by
          rw [← List.toFinset_card_of_nodup h1]
          exact Finset.card_le_card (fun e he => h2 e (List.mem_toFinset.mp he))
        omega
    | succ k ih =>
      intro a t ht hnd hsub hk
      rcases step a t ht hnd hsub with h | ⟨w, h1, h2, h3⟩
      · exact h
      · exact ih a (t ++ [w]) (by simp) h1 h2 (by omega)
  obtain ⟨e0, he0⟩ := hne
  induction e0 using Sym2.ind with
  | h a b =>
    exact claim E.card a [b] (by simp) (by simp [pe]) (by simp [pe, he0]) (by omega)

theorem decomp (N : ℕ) : ∀ (k : ℕ) (E : Finset (Sym2 ℕ)), E.card ≤ k → E ⊆ allE N →
    (∀ v, v < N → gdeg N E v % 2 = 0) →
    ∃ F : List (List ℕ), F.Pairwise VD ∧ (∀ U ∈ F, CT U) ∧ (∀ U ∈ F, ∀ e ∈ ce U, e ∈ E) ∧
      (∀ U ∈ F, ∀ v ∈ U, v < N) ∧ ∀ v, v < N → 2 * (F.map (List.count v)).sum = gdeg N E v := by
  intro k
  induction k with
  | zero =>
    intro E hk _ _
    have : E = ∅ := Finset.card_eq_zero.mp (by omega)
    subst this
    exact ⟨[], by simp, by simp, by simp, by simp, fun v _ => by simp [gdeg_empty]⟩
  | succ k ih =>
    intro E hk hE hev
    rcases Finset.eq_empty_or_nonempty E with rfl | hne
    · exact ⟨[], by simp, by simp, by simp, by simp, fun v _ => by simp [gdeg_empty]⟩
    obtain ⟨l, hl, hlE, hlN⟩ := trail_exists N E hE hev hne
    have hsub : (ce l).toFinset ⊆ E := fun e he => hlE e (List.mem_toFinset.mp he)
    have hcard : (E \ (ce l).toFinset).card < E.card := by
      apply Finset.card_lt_card
      apply Finset.sdiff_ssubset hsub
      obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil (ce l) (ce_ne_nil l hl.1)
      exact ⟨e, List.mem_toFinset.mpr he⟩
    have hdeg : ∀ v, v < N → gdeg N (E \ (ce l).toFinset) v + 2 * l.count v = gdeg N E v := by
      intro v _
      rw [← dg_ce N l hlN hl v]
      have := dg_add4 N (· ∈ E \ (ce l).toFinset) (· ∈ ce l) (· ∈ E) (fun _ => False) (by
        intro e
        refine ⟨?_, by simp, ?_⟩
        · intro h1 h2; rw [mem_sdiff, List.mem_toFinset] at h1; exact h1.2 h2
        · rw [mem_sdiff, List.mem_toFinset]
          constructor
          · rintro (⟨h, _⟩ | h)
            · exact Or.inl h
            · exact Or.inl (hlE e h)
          · rintro (h | h)
            · by_cases h' : e ∈ ce l
              · exact Or.inr h'
              · exact Or.inl ⟨h, h'⟩
            · exact h.elim) v
      rw [dg_false] at this
      unfold gdeg
      omega
    have hE'A : E \ (ce l).toFinset ⊆ allE N := fun e he => hE (mem_sdiff.mp he).1
    have hev' : ∀ v, v < N → gdeg N (E \ (ce l).toFinset) v % 2 = 0 := by
      intro v hv; have := hdeg v hv; have := hev v hv; omega
    obtain ⟨F, h1, h2, h3, h4, h5⟩ := ih (E \ (ce l).toFinset) (by omega) hE'A hev'
    obtain ⟨F', g1, g2, g3, g4, g5⟩ := ins F l h1 h2 hl (by
      intro U hU e he he'
      have := h3 U hU e he'
      rw [mem_sdiff, List.mem_toFinset] at this
      exact this.2 he)
    refine ⟨F', g1, g2, ?_, ?_, ?_⟩
    · intro U hU e he
      rcases g3 U hU e he with h | ⟨U', hU', h⟩
      · exact hlE e h
      · exact (mem_sdiff.mp (h3 U' hU' e h)).1
    · intro U hU v hv
      rcases g4 U hU v hv with h | ⟨U', hU', h⟩
      · exact hlN v h
      · exact h4 U' hU' v h
    · intro v hv
      rw [g5 v, ← hdeg v hv, ← h5 v hv]
      ring

theorem word_of_graph (N : ℕ) (E : Finset (Sym2 ℕ)) (hE : E ⊆ allE N)
    (hev : ∀ v, v < N → gdeg N E v % 2 = 0) :
    ∃ w : List ℕ, (w ≠ [] → CT w) ∧ (∀ v ∈ w, v < N) ∧ ∀ v, v < N → 2 * w.count v = gdeg N E v := by
  obtain ⟨F, h1, h2, _, h4, h5⟩ := decomp N E.card E le_rfl hE hev
  obtain ⟨w, g1, g2, g3⟩ := concat_all F h1 h2
  refine ⟨w, fun hw => g1 ?_, ?_, ?_⟩
  · obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil w hw
    obtain ⟨U, hU, _⟩ := g3 v hv
    exact List.ne_nil_of_mem hU
  · intro v hv
    obtain ⟨U, hU, h⟩ := g3 v hv
    exact h4 U hU v h
  · intro v hv
    rw [g2 v, h5 v hv]


theorem pe_get? : ∀ (q : List ℕ) (p : ℕ), p + 1 < q.length →
    (pe q)[p]? = some s(q.getD p 0, q.getD (p+1) 0)
  | [], p, hp => by simp at hp
  | [_], p, hp => by simp at hp
  | a :: b :: t, p, hp => by
    rw [pe_cc]
    cases p with
    | zero => simp
    | succ p =>
      rw [List.getElem?_cons_succ, pe_get? (b :: t) p (by simp at hp ⊢; omega)]
      simp

theorem count_filter : ∀ (l X : List ℕ) (v : ℕ),
    ((range l.length).filter (fun p => (l ++ X).getD p 0 = v)).card = l.count v
  | [], X, v => by simp
  | a :: l, X, v => by
    rw [Finset.card_filter, List.length_cons, Finset.sum_range_succ']
    simp only [List.cons_append, List.getD_cons_succ, List.getD_cons_zero]
    rw [← Finset.card_filter, count_filter l X v, List.count_cons]
    by_cases hav : a = v
    · subst hav; simp
    · simp [hav]

theorem len_eq_sum_count (K : ℕ) : ∀ (l : List ℕ), (∀ v ∈ l, v < K) →
    ∑ i ∈ range K, l.count i = l.length
  | [], _ => by simp
  | a :: l, hl => by
    have ih := len_eq_sum_count K l (fun v hv => hl v (List.mem_cons_of_mem _ hv))
    have ha : a < K := hl a List.mem_cons_self
    simp only [List.count_cons, Finset.sum_add_distrib, ih, List.length_cons, beq_iff_eq]
    rw [Finset.sum_ite_eq]
    simp [ha]

theorem count_map_inj (τ : ℕ → ℕ) (K : ℕ) (hτ : ∀ a b, a < K → b < K → τ a = τ b → a = b)
    (j : ℕ) (hj : j < K) : ∀ (l : List ℕ), (∀ v ∈ l, v < K) → (l.map τ).count (τ j) = l.count j
  | [], _ => by simp
  | a :: l, hl => by
    have ih := count_map_inj τ K hτ j hj l (fun v hv => hl v (List.mem_cons_of_mem _ hv))
    have ha : a < K := hl a List.mem_cons_self
    rw [List.map_cons, List.count_cons, List.count_cons, ih]
    by_cases haj : a = j
    · subst haj; simp
    · have : τ a ≠ τ j := fun e => haj (hτ a j ha hj e)
      simp [haj, this]

theorem W_of_list (K : ℕ) (w : List ℕ) (hw : w ≠ []) (hK : ∀ v ∈ w, v < K)
    (hnd : (ce w).Nodup) (c : ℕ) (hdiag : ∀ e ∈ ce w, e.IsDiag → e = s(c, c)) :
    ∃ W : ℕ → ℕ, (∀ p, W p < K) ∧ W w.length = W 0 ∧
      (∀ p p', p < w.length → p' < w.length → p ≠ p' →
        ¬((W p = W (p+1) ∧ W p' = W (p'+1)) ∨ s(W p, W (p+1)) = s(W p', W (p'+1)))) ∧
      ∀ v, ((range w.length).filter (fun p => W p = v)).card = w.count v := by
  obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil hw
  have hK0 : 0 < K := lt_of_le_of_lt (Nat.zero_le _) (hK x List.mem_cons_self)
  refine ⟨fun p => (x :: t ++ [x]).getD p 0, ?_, ?_, ?_, ?_⟩
  · intro p
    show (x :: t ++ [x]).getD p 0 < K
    rw [List.getD_eq_getElem?_getD]
    cases hq : (x :: t ++ [x])[p]? with
    | none => simpa using hK0
    | some y =>
      have hy := List.mem_of_getElem? hq
      simp only [Option.getD_some]
      simp only [List.mem_append, List.mem_singleton] at hy
      rcases hy with h | h
      · exact hK y h
      · subst h; exact hK _ List.mem_cons_self
  · show (x :: t ++ [x]).getD (x :: t).length 0 = (x :: t ++ [x]).getD 0 0
    simp
  · intro p p' hp hp' hne hbad
    beta_reduce at hbad
    have hq : ∀ i, i < (x :: t).length → (ce (x :: t))[i]? =
        some s((x :: t ++ [x]).getD i 0, (x :: t ++ [x]).getD (i+1) 0) := by
      intro i hi
      exact pe_get? (x :: t ++ [x]) i (by simp at hi ⊢; omega)
    have e1 := hq p hp
    have e2 := hq p' hp'
    have hlen : p < (ce (x :: t)).length := by
      by_contra hc
      rw [List.getElem?_eq_none (by omega)] at e1
      simp at e1
    have key : s((x :: t ++ [x]).getD p 0, (x :: t ++ [x]).getD (p+1) 0) =
        s((x :: t ++ [x]).getD p' 0, (x :: t ++ [x]).getD (p'+1) 0) := by
      rcases hbad with ⟨h1, h2⟩ | h
      · have d1 := hdiag _ (List.mem_of_getElem? e1) (by rw [Sym2.mk_isDiag_iff]; exact h1)
        have d2 := hdiag _ (List.mem_of_getElem? e2) (by rw [Sym2.mk_isDiag_iff]; exact h2)
        rw [d1, d2]
      · exact h
    rw [key, ← e2] at e1
    exact hne ((hnd.getElem?_inj hlen).mp e1)
  · intro v
    exact count_filter (x :: t) [x] v

theorem sum_perm_range (K : ℕ) (σ : Equiv.Perm (Fin K)) (g : Fin K → ℕ) (r : ℕ) (hr : r < K) :
    ∑ v ∈ univ.filter (fun v => (σ.symm v).val ≤ r), g v =
      ∑ i ∈ range (r+1), (if hi : i < K then g (σ ⟨i, hi⟩) else 0) := by
  rw [Finset.sum_filter, ← Equiv.sum_comp σ]
  simp only [Equiv.symm_apply_apply]
  let F : ℕ → ℕ := fun i => if i ≤ r then (if hi : i < K then g (σ ⟨i, hi⟩) else 0) else 0
  have hF : ∀ j : Fin K, (if j.val ≤ r then g (σ j) else 0) = F j.val := by
    intro j; simp [F, j.isLt]
  rw [Finset.sum_congr rfl (fun j _ => hF j), Fin.sum_univ_eq_sum_range F K]
  simp only [F]
  rw [← Finset.sum_filter]
  apply Finset.sum_congr
  · ext i; simp only [mem_filter, mem_range]; omega
  · intro i _; rfl

theorem sum_perm_all (K : ℕ) (σ : Equiv.Perm (Fin K)) (g : Fin K → ℕ) :
    ∑ v, g v = ∑ i ∈ range K, (if hi : i < K then g (σ ⟨i, hi⟩) else 0) := by
  rw [← Equiv.sum_comp σ]
  let F : ℕ → ℕ := fun i => if hi : i < K then g (σ ⟨i, hi⟩) else 0
  have hF : ∀ j : Fin K, g (σ j) = F j.val := by
    intro j; simp [F, j.isLt]
  rw [Finset.sum_congr rfl (fun j _ => hF j), Fin.sum_univ_eq_sum_range F K]

theorem finish (n h : ℕ) (m : Fin (h+1) → ℕ) (hm : ∑ v, m v = n) (σ : Equiv.Perm (Fin (h+1)))
    (w0 : List ℕ) (hw0 : w0 ≠ []) (hK : ∀ v ∈ w0, v < h+1) (hnd : (ce w0).Nodup) (c : ℕ)
    (hdiag : ∀ e ∈ ce w0, e.IsDiag → e = s(c, c))
    (hcnt : ∀ j : Fin (h+1), w0.count j.val = m (σ j)) :
    ∃ W : ℕ → ℕ, (∀ p, W p < h + 1) ∧ W n = W 0 ∧
      (∀ p p', p < n → p' < n → p ≠ p' →
        ¬((W p = W (p+1) ∧ W p' = W (p'+1)) ∨ s(W p, W (p+1)) = s(W p', W (p'+1)))) ∧
      ∀ v : Fin (h+1), ((Finset.range n).filter (fun p => W p = v.val)).card = m v := by
  let τ : ℕ → ℕ := fun i => if hi : i < h+1 then (σ ⟨i, hi⟩).val else 0
  have hτ : ∀ a b, a < h+1 → b < h+1 → τ a = τ b → a = b := by
    intro a b ha hb e
    simp only [τ, ha, hb, dif_pos] at e
    have := σ.injective (Fin.ext e)
    simpa using this
  have hτK : ∀ a, τ a < h+1 := by
    intro a; simp only [τ]; split_ifs
    · exact (σ _).isLt
    · omega
  have hτj : ∀ j : Fin (h+1), τ j.val = (σ j).val := by
    intro j; simp only [τ, dif_pos j.isLt, Fin.eta]
  have hce : ce (w0.map τ) = (ce w0).map (Sym2.map τ) := ce_map τ w0
  have hEnd : ∀ e ∈ ce w0, ∀ v ∈ e, v < h+1 := fun e he v hv => hK v (ce_mem w0 e he v hv)
  have hinj : ∀ x ∈ ce w0, ∀ y ∈ ce w0, Sym2.map τ x = Sym2.map τ y → x = y := by
    intro x hx y hy hxy
    induction x using Sym2.ind with
    | h a b =>
      induction y using Sym2.ind with
      | h c' e' =>
        have ha := hEnd _ hx a (Sym2.mem_mk_left _ _)
        have hb := hEnd _ hx b (Sym2.mem_mk_right _ _)
        have hc := hEnd _ hy c' (Sym2.mem_mk_left _ _)
        have he := hEnd _ hy e' (Sym2.mem_mk_right _ _)
        simp only [Sym2.map_mk, Sym2.eq_iff] at hxy ⊢
        rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨hτ _ _ ha hc h1, hτ _ _ hb he h2⟩
        · exact Or.inr ⟨hτ _ _ ha he h1, hτ _ _ hb hc h2⟩
  have hnd1 : (ce (w0.map τ)).Nodup := by rw [hce]; exact hnd.map_on hinj
  have hdiag1 : ∀ e ∈ ce (w0.map τ), e.IsDiag → e = s(τ c, τ c) := by
    rw [hce]
    intro e he hd
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
    induction e0 using Sym2.ind with
    | h a b =>
      have ha := hEnd _ he0 a (Sym2.mem_mk_left _ _)
      have hb := hEnd _ he0 b (Sym2.mem_mk_right _ _)
      simp only [Sym2.map_mk, Sym2.mk_isDiag_iff] at hd ⊢
      have hab : a = b := hτ a b ha hb hd
      subst hab
      have := hdiag _ he0 (by simp)
      rw [Sym2.eq_iff] at this
      have hac : a = c := by tauto
      subst hac
      rfl
  have hlen : (w0.map τ).length = n := by
    rw [List.length_map, ← len_eq_sum_count (h+1) w0 hK, ← hm,
      sum_perm_all (h+1) σ m]
    apply Finset.sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    rw [dif_pos hi]
    exact hcnt ⟨i, hi⟩
  have hcnt1 : ∀ v : Fin (h+1), (w0.map τ).count v.val = m v := by
    intro v
    have h1 : v.val = τ (σ.symm v).val := by rw [hτj]; simp
    rw [h1, count_map_inj τ (h+1) hτ _ (σ.symm v).isLt w0 hK, hcnt]
    simp
  obtain ⟨W, h1, h2, h3, h4⟩ := W_of_list (h+1) (w0.map τ) (by simpa using hw0)
    (fun v hv => by obtain ⟨a, _, rfl⟩ := List.mem_map.mp hv; exact hτK a) hnd1 (τ c) hdiag1
  rw [hlen] at h2 h3 h4
  refine ⟨W, h1, h2, h3, ?_⟩
  intro v
  rw [h4 v.val, hcnt1 v]

theorem realize (n h : ℕ) (hn : 3 ≤ n) (m : Fin (h+1) → ℕ) (hm : ∑ v, m v = n)
    (hR : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
      ∃ L : Finset (Fin (h+1)), L.card ≤ 1 ∧ (∀ v ∈ L, 2 ≤ m v) ∧
        let d := fun v => 2*(m v - (if v ∈ L then 1 else 0))
        ∀ S : Finset (Fin (h+1)), S.sum d ≤ S.card*(S.card-1) +
          (Finset.univ \ S).sum (fun v => min S.card (d v))) :
    ∃ W : ℕ → ℕ, (∀ p, W p < h + 1) ∧ W n = W 0 ∧
      (∀ p p', p < n → p' < n → p ≠ p' →
        ¬((W p = W (p+1) ∧ W p' = W (p'+1)) ∨ s(W p, W (p+1)) = s(W p', W (p'+1)))) ∧
      ∀ v : Fin (h+1), ((Finset.range n).filter (fun p => W p = v.val)).card = m v := by
  obtain ⟨L, hL1, hL2, hC0⟩ := hR
  have key : ∀ (inst : DecidableEq (Fin (h+1))) (S : Finset (Fin (h+1))) (g : Fin (h+1) → ℕ),
      @Finset.sum _ _ _ (@SDiff.sdiff _ (@Finset.instSDiff _ inst) Finset.univ S) g =
        ∑ v, g v - ∑ v ∈ S, g v := by
    intro inst S g
    rw [← Finset.sum_sdiff (Finset.subset_univ S) (f := g)]
    exact (Nat.add_sub_cancel _ _).symm
  obtain ⟨d, hd⟩ : ∃ d : Fin (h+1) → ℕ,
      d = fun v => 2 * (m v - @ite ℕ (v ∈ L) (Classical.propDecidable _) 1 0) := ⟨_, rfl⟩
  have hC : ∀ S : Finset (Fin (h+1)), S.sum d ≤ S.card * (S.card - 1) +
      (∑ v, min S.card (d v) - ∑ v ∈ S, min S.card (d v)) := by
    intro S
    have h1 := hC0 S
    rw [key _ S] at h1
    subst hd
    exact h1
  have hdL : ∀ v, v ∈ L → d v = 2 * (m v - 1) := by
    intro v hv; rw [hd]; simp only [if_pos hv]
  have hdN : ∀ v, v ∉ L → d v = 2 * m v := by
    intro v hv; rw [hd]; simp only [if_neg hv, Nat.sub_zero]
  -- sort the degrees
  let σ : Equiv.Perm (Fin (h+1)) := Tuple.sort (fun v => OrderDual.toDual (d v))
  have hmono := Tuple.monotone_sort (fun v => OrderDual.toDual (d v))
  let d' : ℕ → ℕ := fun i => if hi : i < h+1 then d (σ ⟨i, hi⟩) else 0
  have hd'j : ∀ j : Fin (h+1), d' j.val = d (σ j) := by
    intro j; simp only [d', dif_pos j.isLt, Fin.eta]
  have hanti : ∀ i j, i ≤ j → j < h+1 → d' j ≤ d' i := by
    intro i j hij hj
    have hi : i < h+1 := by omega
    have := hmono (show (⟨i, hi⟩ : Fin (h+1)) ≤ ⟨j, hj⟩ from Fin.mk_le_mk.mpr hij)
    simp only [Function.comp, OrderDual.toDual_le_toDual] at this
    simp only [d', dif_pos hi, dif_pos hj]
    exact this
  have hev : ∀ i, d' i % 2 = 0 := by
    intro i
    simp only [d']
    split_ifs with hi
    · by_cases hv : σ ⟨i, hi⟩ ∈ L
      · rw [hdL _ hv]; omega
      · rw [hdN _ hv]; omega
    · rfl
  have hC2 : ∀ r, r < h+1 → ∑ i ∈ range (r+1), d' i ≤
      (r+1)*r + ∑ i ∈ range (h+1) \ range (r+1), min (r+1) (d' i) := by
    intro r hr
    have h1 := hC (univ.filter (fun v => (σ.symm v).val ≤ r))
    have hcard : (univ.filter (fun v : Fin (h+1) => (σ.symm v).val ≤ r)).card = r + 1 := by
      rw [Finset.card_eq_sum_ones, sum_perm_range (h+1) σ (fun _ => 1) r hr]
      rw [Finset.sum_congr rfl (fun i hi => dif_pos (by rw [mem_range] at hi; omega))]
      simp
    rw [hcard, sum_perm_range (h+1) σ d r hr,
      sum_perm_range (h+1) σ (fun v => min (r+1) (d v)) r hr,
      sum_perm_all (h+1) σ (fun v => min (r+1) (d v))] at h1
    have e1 : ∀ i, (if hi : i < h+1 then min (r+1) (d (σ ⟨i, hi⟩)) else 0) = min (r+1) (d' i) := by
      intro i; simp only [d']; split_ifs <;> simp
    simp only [e1] at h1
    have e2 := Finset.sum_sdiff (range_subset_range.mpr (show r + 1 ≤ h + 1 by omega))
      (f := fun i => min (r+1) (d' i))
    have e3 : (r + 1) * (r + 1 - 1) = (r+1) * r := by simp
    change ∑ i ∈ range (r+1), d' i ≤ _ at h1
    omega
  obtain ⟨E, hEA, hEd⟩ := eg_sorted (h+1) d' hanti hev hC2
  obtain ⟨w, hwCT, hwK, hwc⟩ := word_of_graph (h+1) E hEA (fun v hv => by rw [hEd v hv]; exact hev v)
  have hcw : ∀ j : Fin (h+1), 2 * w.count j.val = d (σ j) := by
    intro j; rw [hwc j.val j.isLt, hEd j.val j.isLt, hd'j]
  rcases Nat.lt_or_ge L.card 1 with hL0 | hL0
  · -- no loop
    have hLe : L = ∅ := Finset.card_eq_zero.mp (by omega)
    have hcnt : ∀ j : Fin (h+1), w.count j.val = m (σ j) := by
      intro j; have := hcw j; rw [hdN _ (by simp [hLe])] at this; omega
    have hw0 : w ≠ [] := by
      intro hw
      have : ∑ v, m v = 0 := by
        rw [← Equiv.sum_comp σ]
        apply Finset.sum_eq_zero
        intro j _
        rw [← hcnt j, hw]; simp
      omega
    have hct := hwCT hw0
    exact finish n h m hm σ w hw0 hwK hct.2.1 0
      (fun e he hd => absurd hd (hct.2.2 e he)) hcnt
  · -- one loop at `a`
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (by omega : L.card = 1)
    have haL : a ∈ L := by rw [ha]; exact Finset.mem_singleton_self a
    have hma := hL2 a haL
    have hcw' : ∀ j : Fin (h+1), w.count j.val + (if σ j = a then 1 else 0) = m (σ j) := by
      intro j
      have := hcw j
      by_cases hj : σ j = a
      · rw [hdL _ (hj ▸ haL)] at this; rw [if_pos hj, hj]; rw [hj] at this; omega
      · rw [hdN _ (by rw [ha]; simpa using hj)] at this; rw [if_neg hj]; omega
    set b := (σ.symm a).val with hb
    have hbw : b ∈ w := by
      have := hcw' (σ.symm a)
      simp only [Equiv.apply_symm_apply, if_pos] at this
      rw [← List.count_pos_iff]
      rw [hb]
      omega
    have hw0 : w ≠ [] := List.ne_nil_of_mem hbw
    have hct := hwCT hw0
    obtain ⟨A, B, hAB⟩ := List.append_of_mem hbw
    have hrot := ce_rot A b B
    rw [← hAB] at hrot
    have hce0 : ce (b :: b :: (B ++ A)) = s(b, b) :: ce (b :: (B ++ A)) := rfl
    have hnd0 : (ce (b :: b :: (B ++ A))).Nodup := by
      rw [hce0, List.nodup_cons]
      refine ⟨fun hm' => ?_, hrot.nodup_iff.mp hct.2.1⟩
      exact hct.2.2 _ (hrot.symm.subset hm') (by simp)
    refine finish n h m hm σ (b :: b :: (B ++ A)) (by simp) ?_ hnd0 b ?_ ?_
    · intro v hv
      simp only [List.mem_cons, List.mem_append] at hv
      have hbK : b < h + 1 := (σ.symm a).isLt
      rcases hv with rfl | rfl | hv | hv
      · exact hbK
      · exact hbK
      · exact hwK v (by rw [hAB]; simp [hv])
      · exact hwK v (by rw [hAB]; simp [hv])
    · intro e he hd
      rw [hce0] at he
      rcases List.mem_cons.mp he with rfl | he
      · rfl
      · exact absurd hd (hct.2.2 e (hrot.symm.subset he))
    · intro j
      have h1 := hcw' j
      have h2 : (b :: b :: (B ++ A)).count j.val = w.count j.val + (if b = j.val then 1 else 0) := by
        rw [hAB]
        simp only [List.count_cons, List.count_append, beq_iff_eq]
        split_ifs <;> omega
      rw [h2, ← h1]
      congr 1
      have : (b = j.val) ↔ (σ j = a) := by
        rw [hb]
        constructor
        · intro e
          have : σ.symm a = j := Fin.ext e
          rw [← this]; simp
        · intro e
          rw [← e]; simp
      simp only [this]


end PEqualNP.Outside.L_lib_1754_aux

open PEqualNP.Outside.L_lib_1754_aux in
theorem PEqualNP.Outside.L_lib_1754 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n h : Nat) (σ : Equiv.Perm (Fin n)), 3 ≤ n →
  (∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y) →
  let ColSet := Finset (Fin n)
  let good := fun π : Equiv.Perm (Fin n) => ∀ i, π i = i ∨ π i = σ i
  let works := fun (P : Fin h → ColSet) =>
    ∀ (U : ColSet) (π ρ : Equiv.Perm (Fin n)), U.card = 2 → good π → good ρ →
      let S := U.image (fun i => π i)
      let T := U.image (fun i => ρ i)
      (∀ j, (S ∩ P j).card % 2 = (T ∩ P j).card % 2) → S = T
  let cost := fun (P : Fin h → ColSet) => ∑ j, (P j).card
  let disj := fun (P : Fin h → ColSet) => ∀ i j, i ≠ j → Disjoint (P i) (P j)
  let cap := (h+1)*(h/2)+1
  (∀ m : Fin (h+1) → Nat, (∑ v, m v) = n →
    ((∃ P, disj P ∧ works P ∧ ∀ j, (P j).card = m j.succ) ↔
      ∃ L : Finset (Fin (h+1)), L.card ≤ 1 ∧ (∀ v ∈ L, 2 ≤ m v) ∧
        let d := fun v => 2*(m v - (if v ∈ L then 1 else 0))
        ∀ S : Finset (Fin (h+1)), S.sum d ≤ S.card*(S.card-1) +
          (Finset.univ \ S).sum (fun v => min S.card (d v)))) ∧
  (∀ P, disj P → works P → n ≤ cap ∧ n ≤ cost P + h/2 + 1) ∧
  (n = cap → ∃ P, disj P ∧ works P ∧ cost P + h/2 + 1 = n) := by
  intro n h σ hn hcyc ColSet good works cost disj cap
  -- common facts for a disjoint family
  have hcard : ∀ (ℓ : Fin n → Fin (h+1)) (P : Fin h → ColSet),
      (∀ j i, i ∈ P j ↔ ℓ i = j.succ) → ∀ j, (P j).card = vis ℓ j.succ := by
    intro ℓ P hP j
    unfold vis
    congr 1
    ext i
    simp [hP]
  refine ⟨?_, ?_, ?_⟩
  · intro m hm
    constructor
    · rintro ⟨P, hd, hw, hsz⟩
      obtain ⟨ℓ, hP⟩ := exists_label P hd
      have hT : Trail σ ℓ := (works_iff (inst := fun a b => Classical.propDecidable (a = b)) σ hn hcyc ℓ P hP).mp hw
      have hm' : ∀ v, m v = vis ℓ v := by
        have e1 : ∀ j : Fin h, m j.succ = vis ℓ j.succ := fun j => (hsz j).symm.trans (hcard ℓ P hP j)
        have e2 := sum_vis ℓ
        rw [Fin.sum_univ_succ] at hm e2
        have e3 : ∑ j : Fin h, m j.succ = ∑ j : Fin h, vis ℓ j.succ :=
          Finset.sum_congr rfl (fun j _ => e1 j)
        intro v
        refine Fin.cases ?_ (fun j => e1 j) v
        omega
      refine ⟨loopSet σ ℓ, loopSet_card σ ℓ hT, ?_, ?_⟩
      · intro v hv
        rw [hm' v]
        exact vis_ge_two σ ℓ v (by omega) hcyc hv
      · intro d S
        have hd' : d = deg σ ℓ := by
          funext v
          have := deg_eq σ ℓ v
          simp only [d]
          rw [hm' v]
          split_ifs with hv
          · rw [dart_diag_mem σ ℓ hT v hv] at this; omega
          · rw [dart_diag_not_mem σ ℓ v hv] at this; omega
        rw [hd']
        convert eg_deg σ ℓ hT S using 3
        ext x
        simp
    · intro hR
      obtain ⟨W, hW, hW0, hTw, hcnt⟩ := realize n h hn m hm hR
      obtain ⟨ℓ, hTr, hvis⟩ := trail_of_word σ (by omega) hcyc W hW hW0 hTw
      let P : Fin h → Finset (Fin n) := fun j => Finset.univ.filter (fun i => ℓ i = j.succ)
      have hP : ∀ j i, i ∈ P j ↔ ℓ i = j.succ := by intro j i; simp [P]
      refine ⟨P, disj_of_label ℓ P hP,
        (works_iff (inst := fun a b => Classical.propDecidable (a = b)) σ hn hcyc ℓ P hP).mpr hTr, ?_⟩
      intro j
      rw [hcard ℓ P hP j, hvis, hcnt]
  · intro P hd hw
    obtain ⟨ℓ, hP⟩ := exists_label P hd
    have hT : Trail σ ℓ := (works_iff (inst := fun a b => Classical.propDecidable (a = b)) σ hn hcyc ℓ P hP).mp hw
    obtain ⟨c1, c2⟩ := conj2_core σ ℓ hT
    refine ⟨c1, ?_⟩
    have e2 := sum_vis ℓ
    rw [Fin.sum_univ_succ] at e2
    have e3 : cost P = ∑ j : Fin h, vis ℓ j.succ :=
      Finset.sum_congr rfl (fun j _ => hcard ℓ P hP j)
    rw [e3]
    omega
  · intro hcap
    obtain ⟨hW, hW0, hTw, hz⟩ := xw_props h
    have hN : n = tl (h+1) + 1 := by rw [tl_formula h]; exact hcap
    rw [← hN] at hW0 hTw hz
    obtain ⟨ℓ, hTr, hvis⟩ := trail_of_word σ (by omega) hcyc (xw h) hW hW0 hTw
    let P : Fin h → Finset (Fin n) := fun j => Finset.univ.filter (fun i => ℓ i = j.succ)
    have hP : ∀ j i, i ∈ P j ↔ ℓ i = j.succ := by intro j i; simp [P]
    refine ⟨P, disj_of_label ℓ P hP,
      (works_iff (inst := fun a b => Classical.propDecidable (a = b)) σ hn hcyc ℓ P hP).mpr hTr, ?_⟩
    have e2 := sum_vis ℓ
    rw [Fin.sum_univ_succ] at e2
    have e3 : cost P = ∑ j : Fin h, vis ℓ j.succ :=
      Finset.sum_congr rfl (fun j _ => hcard ℓ P hP j)
    have e4 : vis ℓ 0 = h/2 + 1 := by
      rw [hvis 0, Fin.val_zero]
      exact hz
    show cost P + h/2 + 1 = n
    rw [e3]
    omega

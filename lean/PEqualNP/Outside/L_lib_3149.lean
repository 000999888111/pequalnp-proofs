import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3149

open Finset

theorem hpos {k : ℕ} (h w : Fin k → ℚ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, h i * w i = 0)
    (hex : ∃ i, 0 < h i ∧ 0 < w i) : ∃ i, h i < 0 ∧ 0 < w i := by
  by_contra hc
  push Not at hc
  obtain ⟨i0, h1, h2⟩ := hex
  have : 0 < ∑ i, h i * w i := by
    apply Finset.sum_pos'
    · intro i _
      rcases le_or_gt 0 (h i) with hh | hh
      · exact mul_nonneg hh (hw i)
      · have := hc i hh
        have : w i = 0 := le_antisymm this (hw i)
        simp [this]
    · exact ⟨i0, mem_univ _, mul_pos h1 h2⟩
  linarith

theorem dep (n m : ℕ) (masks : Fin m → Finset (Fin n)) (e : Fin (m + 2) → Fin n) (he : Function.Injective e) :
    ∃ A B : Finset (Fin n), A ⊆ univ.image e ∧ B ⊆ univ.image e ∧ A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
      ∀ j, ((∃ a ∈ A, a ∈ masks j) ↔ (∃ b ∈ B, b ∈ masks j)) := by
  classical
  let v : Fin (m + 2) → (Option (Fin m) → ℚ) := fun i o =>
    Option.elim o 1 (fun j => if e i ∈ masks j then 1 else 0)
  have hnot : ¬ LinearIndependent ℚ v := by
    intro h
    have := h.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card] at this
    simp at this
  obtain ⟨g, hg, i0, hi0⟩ := Fintype.not_linearIndependent_iff.mp hnot
  have hsum : ∀ o, ∑ i, g i * v i o = 0 := by
    intro o
    have := congrFun hg o
    simpa [Finset.sum_apply] using this
  have hsumn : ∀ o, ∑ i, (-g i) * v i o = 0 := by
    intro o
    have := hsum o
    simp only [neg_mul, Finset.sum_neg_distrib, this, neg_zero]
  have hv0 : ∀ i o, 0 ≤ v i o := by
    intro i o
    cases o with
    | none => simp [v]
    | some j => simp only [v, Option.elim]; split_ifs <;> norm_num
  have hvnone : ∀ i, v i none = 1 := fun i => rfl
  have hvsome : ∀ i j, (0 < v i (some j)) ↔ e i ∈ masks j := by
    intro i j
    simp only [v, Option.elim]
    split_ifs with h <;> simp [h]
  refine ⟨(univ.filter (fun i => 0 < g i)).image e, (univ.filter (fun i => g i < 0)).image e,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.image_subset_image (filter_subset _ _)
  · exact Finset.image_subset_image (filter_subset _ _)
  · rcases lt_or_gt_of_ne hi0 with h | h
    · obtain ⟨i, hi, -⟩ := hpos (fun i => -g i) (fun i => v i none) (fun i => hv0 i none) (hsumn none)
        ⟨i0, by simp; linarith, by rw [hvnone]; norm_num⟩
      exact ⟨e i, mem_image.mpr ⟨i, by simp; linarith, rfl⟩⟩
    · exact ⟨e i0, mem_image.mpr ⟨i0, by simp; exact h, rfl⟩⟩
  · rcases lt_or_gt_of_ne hi0 with h | h
    · exact ⟨e i0, mem_image.mpr ⟨i0, by simp; exact h, rfl⟩⟩
    · obtain ⟨i, hi, -⟩ := hpos g (fun i => v i none) (fun i => hv0 i none) (hsum none)
        ⟨i0, h, by rw [hvnone]; norm_num⟩
      exact ⟨e i, mem_image.mpr ⟨i, by simp; exact hi, rfl⟩⟩
  · rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
    obtain ⟨i', hi', hii'⟩ := mem_image.mp hb
    have := he hii'
    subst this
    simp at hi hi'
    linarith
  · intro j
    constructor
    · rintro ⟨a, ha, haj⟩
      obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
      simp at hi
      obtain ⟨i', hi', hw⟩ := hpos g (fun i => v i (some j)) (fun i => hv0 i _) (hsum _)
        ⟨i, hi, (hvsome i j).mpr haj⟩
      exact ⟨e i', mem_image.mpr ⟨i', by simp; exact hi', rfl⟩, (hvsome i' j).mp hw⟩
    · rintro ⟨a, ha, haj⟩
      obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
      simp at hi
      obtain ⟨i', hi', hw⟩ := hpos (fun i => -g i) (fun i => v i (some j)) (fun i => hv0 i _) (hsumn _)
        ⟨i, by simp; linarith, (hvsome i j).mpr haj⟩
      exact ⟨e i', mem_image.mpr ⟨i', by simp at hi' ⊢; linarith, rfl⟩, (hvsome i' j).mp hw⟩

open Finset

theorem fin3 : ∀ a b c d : Fin 3, a ≠ b → c ≠ a → c ≠ b → d ≠ a → d ≠ b → c = d := by decide

theorem fin3c : ∀ p r s t : Fin 3, s ≠ t →
    ((if p = s then (0 : ℕ) else if p = t then 1 else 2) = (if r = s then 0 else if r = t then 1 else 2) ↔ p = r) := by
  decide

theorem swap {n : ℕ} (M P Q1 Q2 : Finset (Fin n)) (u : Fin n) (hu1 : u ∉ Q1) (hu2 : u ∉ Q2)
    (hq : (∃ a ∈ Q1, a ∈ M) ↔ (∃ b ∈ Q2, b ∈ M)) :
    (∀ v ∈ M, v ≠ u → v ∉ P ∪ Q1) ↔ (∀ v ∈ M, v ≠ u → v ∉ P ∪ Q2) := by
  constructor
  · intro H v hv hvu hm
    rcases Finset.mem_union.mp hm with h | h
    · exact H v hv hvu (Finset.mem_union_left _ h)
    · obtain ⟨a, ha, haM⟩ := hq.mpr ⟨v, h, hv⟩
      exact H a haM (fun e => hu1 (e ▸ ha)) (Finset.mem_union_right _ ha)
  · intro H v hv hvu hm
    rcases Finset.mem_union.mp hm with h | h
    · exact H v hv hvu (Finset.mem_union_left _ h)
    · obtain ⟨a, ha, haM⟩ := hq.mp ⟨v, h, hv⟩
      exact H a haM (fun e => hu2 (e ▸ ha)) (Finset.mem_union_right _ ha)

end PEqualNP.Outside.L_lib_3149

theorem PEqualNP.Outside.L_lib_3149 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let replies := fun {n q : Nat} (x : Fin n → Fin q) (S : Finset (Fin n)) (u : Fin n) =>
  decide (∀ v ∈ S, v ≠ u → x v ≠ x u)
let part := fun {n q : Nat} (x : Fin n → Fin q) (u v : Fin n) => decide (x u = x v)
(∀ n : Nat, 3 ≤ n →
  let V := Fin n
  let R := V → Bool
  ∃ (S : Finset V) (nextMask : R → Finset V) (read : R → R → V → V → Bool),
    ∀ x : V → Fin 3, Function.Surjective x →
      let a := replies x S
      read a (replies x (nextMask a)) = part x) ∧
(∀ n q m : Nat, 3 ≤ q → 2*m+q+2 ≤ n →
  ∀ masks : Fin m → Finset (Fin n),
    ∃ x y : Fin n → Fin q, Function.Surjective x ∧ Function.Surjective y ∧
      part x ≠ part y ∧ ∀ j, replies x (masks j) = replies y (masks j))) := by
  intro replies part
  have hrep : ∀ {n q : ℕ} (x : Fin n → Fin q) (S : Finset (Fin n)) (u : Fin n),
      replies x S u = true ↔ ∀ v ∈ S, v ≠ u → x v ≠ x u := by
    intro n q x S u
    simp only [replies, decide_eq_true_iff]
  have hpart : ∀ {n q : ℕ} (x : Fin n → Fin q) (u v : Fin n), part x u v = true ↔ x u = x v := by
    intro n q x u v
    simp only [part, decide_eq_true_iff]
  have hsing : ∀ {n : ℕ} (x : Fin n → Fin 3) (c u : Fin n),
      (u = c ∨ replies x {c} u = false) ↔ x u = x c := by
    intro n x c u
    by_cases h : u = c
    · subst h; simp
    · have key : replies x {c} u = true ↔ x c ≠ x u := by
        rw [hrep]
        constructor
        · intro H; exact H c (Finset.mem_singleton_self c) (fun e => h e.symm)
        · intro H v hv _; rw [Finset.mem_singleton.mp hv]; exact H
      constructor
      · rintro (h' | h')
        · exact absurd h' h
        · by_contra hne
          have := key.mpr (fun e => hne e.symm)
          rw [h'] at this; exact Bool.false_ne_true this
      · intro he
        right
        cases hr : replies x {c} u
        · rfl
        · exact absurd (he.symm) (key.mp hr)
  refine ⟨?_, ?_⟩
  · intro n hn
    let o : Fin n := ⟨0, by omega⟩
    let pick : (Fin n → Bool) → Fin n := fun a =>
      if h : ∃ u, a u = true ∧ u ≠ o then Classical.choose h else o
    let cl : (Fin n → Bool) → (Fin n → Bool) → Fin n → ℕ := fun a b u =>
      if u = o ∨ a u = false then 0 else if u = pick a ∨ b u = false then 1 else 2
    refine ⟨{o}, fun a => {pick a}, fun a b u v => decide (cl a b u = cl a b v), ?_⟩
    intro x hx
    obtain ⟨u1, hu1⟩ := hx (x o + 1)
    have hne1 : x u1 ≠ x o := by
      rw [hu1]; generalize x o = c; revert c; decide
    have hex : ∃ u, replies x {o} u = true ∧ u ≠ o := by
      refine ⟨u1, ?_, fun e => hne1 (e ▸ rfl)⟩
      cases hr : replies x {o} u1
      · exact absurd ((hsing x o u1).mp (Or.inr hr)) hne1
      · rfl
    obtain ⟨w, hwdef⟩ : ∃ w, w = pick (replies x {o}) := ⟨_, rfl⟩
    have hw : replies x {o} w = true ∧ w ≠ o := by
      rw [hwdef]; simp only [pick, dif_pos hex]; exact Classical.choose_spec hex
    have hxw : x w ≠ x o := by
      intro e
      rcases (hsing x o w).mpr e with h | h
      · exact hw.2 h
      · rw [h] at hw; exact Bool.false_ne_true hw.1
    have hcl : ∀ u, cl (replies x {o}) (replies x {pick (replies x {o})}) u =
        (if x u = x o then 0 else if x u = x w then 1 else 2) := by
      intro u
      have e1 := hsing x o u
      have e2 := hsing x w u
      simp only [cl]
      rw [← hwdef]
      by_cases h1 : x u = x o
      · rw [if_pos (e1.mpr h1), if_pos h1]
      · rw [if_neg (fun h => h1 (e1.mp h)), if_neg h1]
        by_cases h2 : x u = x w
        · rw [if_pos (e2.mpr h2), if_pos h2]
        · rw [if_neg (fun h => h2 (e2.mp h)), if_neg h2]
    funext u v
    show decide _ = part x u v
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_iff, hpart, hcl u, hcl v]
    have L := PEqualNP.Outside.L_lib_3149.fin3c (x u) (x v) (x o) (x w) (Ne.symm hxw)
    convert L using 2
  · intro n q m hq hn masks
    let e1 : Fin (m + 2) → Fin n := fun i => ⟨i.val, by omega⟩
    let e2 : Fin (m + 2) → Fin n := fun i => ⟨m + 2 + i.val, by omega⟩
    have he1 : Function.Injective e1 := by
      intro i j h; exact Fin.ext (by simpa [e1] using congrArg Fin.val h)
    have he2 : Function.Injective e2 := by
      intro i j h; exact Fin.ext (by simpa [e2] using congrArg Fin.val h)
    obtain ⟨A, B, hA, hB, hAne, hBne, hAB, hAB'⟩ := PEqualNP.Outside.L_lib_3149.dep n m masks e1 he1
    obtain ⟨C, D, hC, hD, hCne, hDne, hCD, hCD'⟩ := PEqualNP.Outside.L_lib_3149.dep n m masks e2 he2
    have r1 : ∀ a, a ∈ Finset.univ.image e1 → a.val < m + 2 := by
      intro a ha; obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha; exact i.isLt
    have r2 : ∀ a, a ∈ Finset.univ.image e2 → m + 2 ≤ a.val ∧ a.val < 2 * m + 4 := by
      intro a ha; obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha; simp only [e2]; omega
    have rA : ∀ a ∈ A, a.val < m + 2 := fun a h => r1 a (hA h)
    have rB : ∀ a ∈ B, a.val < m + 2 := fun a h => r1 a (hB h)
    have rC : ∀ a ∈ C, m + 2 ≤ a.val ∧ a.val < 2 * m + 4 := fun a h => r2 a (hC h)
    have rD : ∀ a ∈ D, m + 2 ≤ a.val ∧ a.val < 2 * m + 4 := fun a h => r2 a (hD h)
    have nAB : ∀ a, a ∈ A → a ∉ B := fun a h h' => Finset.disjoint_left.mp hAB h h'
    have nCD : ∀ a, a ∈ C → a ∉ D := fun a h h' => Finset.disjoint_left.mp hCD h h'
    let c0 : Fin q := ⟨0, by omega⟩
    let c1 : Fin q := ⟨1, by omega⟩
    let extra : Fin n → Fin q := fun u =>
      if h : 2 * m + 4 ≤ u.val ∧ u.val < 2 * m + 4 + (q - 2) then ⟨u.val - (2 * m + 4) + 2, by omega⟩
      else ⟨2, by omega⟩
    have hext : ∀ u, 2 ≤ (extra u).val := by
      intro u; simp only [extra]; split_ifs <;> simp
    let x : Fin n → Fin q := fun u => if u ∈ A ∪ C then c0 else if u ∈ B ∪ D then c1 else extra u
    let y : Fin n → Fin q := fun u => if u ∈ A ∪ D then c0 else if u ∈ B ∪ C then c1 else extra u
    have hc01 : c0 ≠ c1 := by intro h; have := congrArg Fin.val h; simp [c0, c1] at this
    have hex0 : ∀ u, extra u ≠ c0 := by
      intro u h; have := hext u; rw [h] at this; simp [c0] at this
    have hex1 : ∀ u, extra u ≠ c1 := by
      intro u h; have := hext u; rw [h] at this; simp [c1] at this
    have hx0 : ∀ v, x v = c0 ↔ v ∈ A ∪ C := by
      intro v; simp only [x]
      split_ifs with h1 h2
      · simp [h1]
      · simp only [h1, iff_false]; exact fun h => hc01 h.symm
      · simp only [h1, iff_false]; exact hex0 v
    have hx1 : ∀ v, x v = c1 ↔ v ∈ B ∪ D := by
      intro v; simp only [x]
      split_ifs with h1 h2
      · simp only [hc01, false_iff]
        rcases Finset.mem_union.mp h1 with h | h
        · intro hm; rcases Finset.mem_union.mp hm with h' | h'
          · exact nAB v h h'
          · have := rA v h; have := (rD v h').1; omega
        · intro hm; rcases Finset.mem_union.mp hm with h' | h'
          · have := rB v h'; have := (rC v h).1; omega
          · exact nCD v h h'
      · simp [h2]
      · simp only [h2, iff_false]; exact hex1 v
    have hy0 : ∀ v, y v = c0 ↔ v ∈ A ∪ D := by
      intro v; simp only [y]
      split_ifs with h1 h2
      · simp [h1]
      · simp only [h1, iff_false]; exact fun h => hc01 h.symm
      · simp only [h1, iff_false]; exact hex0 v
    have hy1 : ∀ v, y v = c1 ↔ v ∈ B ∪ C := by
      intro v; simp only [y]
      split_ifs with h1 h2
      · simp only [hc01, false_iff]
        rcases Finset.mem_union.mp h1 with h | h
        · intro hm; rcases Finset.mem_union.mp hm with h' | h'
          · exact nAB v h h'
          · have := rA v h; have := (rC v h').1; omega
        · intro hm; rcases Finset.mem_union.mp hm with h' | h'
          · have := rB v h'; have := (rD v h).1; omega
          · exact nCD v h' h
      · simp [h2]
      · simp only [h2, iff_false]; exact hex1 v
    have hbig : ∀ k : Fin q, 2 ≤ k.val →
        ∃ u : Fin n, u ∉ A ∪ C ∧ u ∉ B ∪ D ∧ u ∉ A ∪ D ∧ u ∉ B ∪ C ∧ extra u = k := by
      intro k hk
      have hkq := k.isLt
      let u : Fin n := ⟨2 * m + 4 + (k.val - 2), by omega⟩
      have uA : u ∉ A := fun h => by have := rA u h; simp only [u] at this; omega
      have uB : u ∉ B := fun h => by have := rB u h; simp only [u] at this; omega
      have uC : u ∉ C := fun h => by have := (rC u h).2; simp only [u] at this; omega
      have uD : u ∉ D := fun h => by have := (rD u h).2; simp only [u] at this; omega
      refine ⟨u, by simp [uA, uC], by simp [uB, uD], by simp [uA, uD], by simp [uB, uC], ?_⟩
      apply Fin.ext
      simp only [extra, u]
      rw [dif_pos (by omega)]
      simp only
      omega
    obtain ⟨a0, ha0⟩ := hAne
    obtain ⟨b0, hb0⟩ := hBne
    obtain ⟨cc, hcc⟩ := hCne
    refine ⟨x, y, ?_, ?_, ?_, ?_⟩
    · intro k
      by_cases hk0 : k.val = 0
      · exact ⟨a0, ((hx0 a0).mpr (Finset.mem_union_left _ ha0)).trans (Fin.ext (by simp [c0, hk0]))⟩
      by_cases hk1 : k.val = 1
      · exact ⟨b0, ((hx1 b0).mpr (Finset.mem_union_left _ hb0)).trans (Fin.ext (by simp [c1, hk1]))⟩
      obtain ⟨u, h1, h2, -, -, hu⟩ := hbig k (by omega)
      refine ⟨u, ?_⟩
      simp only [x, if_neg h1, if_neg h2, hu]
    · intro k
      by_cases hk0 : k.val = 0
      · exact ⟨a0, ((hy0 a0).mpr (Finset.mem_union_left _ ha0)).trans (Fin.ext (by simp [c0, hk0]))⟩
      by_cases hk1 : k.val = 1
      · exact ⟨b0, ((hy1 b0).mpr (Finset.mem_union_left _ hb0)).trans (Fin.ext (by simp [c1, hk1]))⟩
      obtain ⟨u, -, -, h3, h4, hu⟩ := hbig k (by omega)
      refine ⟨u, ?_⟩
      simp only [y, if_neg h3, if_neg h4, hu]
    · intro h
      have h1 := congrFun (congrFun h a0) cc
      have e1 : part x a0 cc = true := (hpart x a0 cc).mpr
        (((hx0 a0).mpr (Finset.mem_union_left _ ha0)).trans ((hx0 cc).mpr (Finset.mem_union_right _ hcc)).symm)
      have e2 : part y a0 cc = false := by
        cases hh : part y a0 cc
        · rfl
        · have := (hpart y a0 cc).mp hh
          rw [(hy0 a0).mpr (Finset.mem_union_left _ ha0), (hy1 cc).mpr (Finset.mem_union_right _ hcc)] at this
          exact absurd this hc01
      rw [e1, e2] at h1
      exact Bool.noConfusion h1
    · intro j
      funext u
      apply Bool.eq_iff_iff.mpr
      rw [hrep, hrep]
      have conv : ∀ (z : Fin n → Fin q) (cls : Finset (Fin n)), (∀ v, z v = z u ↔ v ∈ cls) →
          ((∀ v ∈ masks j, v ≠ u → z v ≠ z u) ↔ (∀ v ∈ masks j, v ≠ u → v ∉ cls)) := by
        intro z cls hz
        constructor
        · intro H v hv hvu hm; exact H v hv hvu ((hz v).mpr hm)
        · intro H v hv hvu he; exact H v hv hvu ((hz v).mp he)
      by_cases uA : u ∈ A
      · have xu : x u = c0 := (hx0 u).mpr (Finset.mem_union_left _ uA)
        have yu : y u = c0 := (hy0 u).mpr (Finset.mem_union_left _ uA)
        rw [conv x (A ∪ C) (fun v => by rw [xu]; exact hx0 v), conv y (A ∪ D) (fun v => by rw [yu]; exact hy0 v)]
        exact PEqualNP.Outside.L_lib_3149.swap _ A C D u
          (fun h => by have := rA u uA; have := (rC u h).1; omega)
          (fun h => by have := rA u uA; have := (rD u h).1; omega) (hCD' j)
      by_cases uB : u ∈ B
      · have xu : x u = c1 := (hx1 u).mpr (Finset.mem_union_left _ uB)
        have yu : y u = c1 := (hy1 u).mpr (Finset.mem_union_left _ uB)
        rw [conv x (B ∪ D) (fun v => by rw [xu]; exact hx1 v), conv y (B ∪ C) (fun v => by rw [yu]; exact hy1 v)]
        exact PEqualNP.Outside.L_lib_3149.swap _ B D C u
          (fun h => by have := rB u uB; have := (rD u h).1; omega)
          (fun h => by have := rB u uB; have := (rC u h).1; omega) (hCD' j).symm
      by_cases uC : u ∈ C
      · have xu : x u = c0 := (hx0 u).mpr (Finset.mem_union_right _ uC)
        have yu : y u = c1 := (hy1 u).mpr (Finset.mem_union_right _ uC)
        rw [conv x (C ∪ A) (fun v => by rw [xu, Finset.union_comm]; exact hx0 v),
          conv y (C ∪ B) (fun v => by rw [yu, Finset.union_comm]; exact hy1 v)]
        exact PEqualNP.Outside.L_lib_3149.swap _ C A B u uA uB (hAB' j)
      by_cases uD : u ∈ D
      · have xu : x u = c1 := (hx1 u).mpr (Finset.mem_union_right _ uD)
        have yu : y u = c0 := (hy0 u).mpr (Finset.mem_union_right _ uD)
        rw [conv x (D ∪ B) (fun v => by rw [xu, Finset.union_comm]; exact hx1 v),
          conv y (D ∪ A) (fun v => by rw [yu, Finset.union_comm]; exact hy0 v)]
        exact PEqualNP.Outside.L_lib_3149.swap _ D B A u uB uA (hAB' j).symm
      · have n1 : u ∉ A ∪ C := by simp [uA, uC]
        have n2 : u ∉ B ∪ D := by simp [uB, uD]
        have n3 : u ∉ A ∪ D := by simp [uA, uD]
        have n4 : u ∉ B ∪ C := by simp [uB, uC]
        have xu : x u = extra u := by simp only [x, if_neg n1, if_neg n2]
        have yu : y u = extra u := by simp only [y, if_neg n3, if_neg n4]
        have hxy : ∀ v, x v = x u ↔ y v = y u := by
          intro v
          rw [xu, yu]
          by_cases vA : v ∈ A
          · rw [(hx0 v).mpr (Finset.mem_union_left _ vA), (hy0 v).mpr (Finset.mem_union_left _ vA)]
          by_cases vB : v ∈ B
          · rw [(hx1 v).mpr (Finset.mem_union_left _ vB), (hy1 v).mpr (Finset.mem_union_left _ vB)]
          by_cases vC : v ∈ C
          · rw [(hx0 v).mpr (Finset.mem_union_right _ vC), (hy1 v).mpr (Finset.mem_union_right _ vC)]
            exact ⟨fun h => absurd h.symm (hex0 u), fun h => absurd h.symm (hex1 u)⟩
          by_cases vD : v ∈ D
          · rw [(hx1 v).mpr (Finset.mem_union_right _ vD), (hy0 v).mpr (Finset.mem_union_right _ vD)]
            exact ⟨fun h => absurd h.symm (hex1 u), fun h => absurd h.symm (hex0 u)⟩
          have m1 : v ∉ A ∪ C := by simp [vA, vC]
          have m2 : v ∉ B ∪ D := by simp [vB, vD]
          have m3 : v ∉ A ∪ D := by simp [vA, vD]
          have m4 : v ∉ B ∪ C := by simp [vB, vC]
          simp only [x, y, if_neg m1, if_neg m2, if_neg m3, if_neg m4]
        constructor
        · intro H v hv hvu he; exact H v hv hvu ((hxy v).mpr he)
        · intro H v hv hvu he; exact H v hv hvu ((hxy v).mp he)

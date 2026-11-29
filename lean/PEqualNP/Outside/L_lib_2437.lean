import PEqualNP.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace PEqualNP.Outside.L_lib_2437_aux

def cube3 (n : ℕ) (z : Fin n → ℤ) : Prop := ∀ i, (z i).natAbs ≤ 1

def total3 (n : ℕ) (z : Fin n → ℤ) : ℤ := ∑ i : Fin n, z i

def positives3 (n : ℕ) (z : Fin n → ℤ) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => 0 < z i)).card

def pref3 (n : ℕ) (o : Fin n ≃ Fin n) (z : Fin n → ℤ) (a : Fin n) : ℤ :=
  ∑ i : Fin n, if i < a then z (o i) else 0

def detects3 (n t : ℕ) (o : Fin n ≃ Fin n) (z : Fin n → ℤ) : Prop :=
  ∃ a b : Fin n, t < (pref3 n o z a - pref3 n o z b).natAbs

def covers3 (n t f q : ℕ) : Prop :=
  open Classical in
  ∃ orders : Fin q → (Fin n ≃ Fin n), ∀ z : Fin n → ℤ,
    cube3 n z → total3 n z = 0 → t < positives3 n z →
    f < (Finset.univ.filter (fun j : Fin q => detects3 n t (orders j) z)).card

lemma pref3_sub_eq (n : ℕ) (o : Fin n ≃ Fin n) (z : Fin n → ℤ) (a b : Fin n) (hab : a ≤ b) :
    pref3 n o z b - pref3 n o z a = ∑ i : Fin n, if a ≤ i ∧ i < b then z (o i) else 0 := by
  dsimp only [pref3]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi1 : i < a
  · have hi2 : i < b := lt_of_lt_of_le hi1 hab
    have hnot : ¬ (a ≤ i ∧ i < b) := fun h => not_le.mpr hi1 h.1
    rw [if_pos hi2, if_pos hi1, if_neg hnot, sub_self]
  · have ha : a ≤ i := le_of_not_gt hi1
    by_cases hi2 : i < b
    · rw [if_pos hi2, if_neg hi1, if_pos ⟨ha, hi2⟩, sub_zero]
    · have hnot : ¬ (a ≤ i ∧ i < b) := fun h => hi2 h.2
      rw [if_neg hi2, if_neg hi1, if_neg hnot, sub_self]

lemma detects3_iff_ordered (n t : ℕ) (o : Fin n ≃ Fin n) (z : Fin n → ℤ) :
    detects3 n t o z ↔ ∃ a b : Fin n, a ≤ b ∧ t < (pref3 n o z b - pref3 n o z a).natAbs := by
  constructor
  · rintro ⟨a, b, h⟩
    rcases le_total a b with hab | hba
    · refine ⟨a, b, hab, ?_⟩
      rwa [show (pref3 n o z b - pref3 n o z a).natAbs = (pref3 n o z a - pref3 n o z b).natAbs by omega]
    · exact ⟨b, a, hba, h⟩
  · rintro ⟨a, b, _, h⟩
    exact ⟨b, a, h⟩

lemma mk_vec_props (n s : ℕ) (P N : Finset (Fin n)) (hP : P.card = s) (hN : N.card = s)
    (hdisj : Disjoint P N) :
    let z : Fin n → ℤ := fun i => if i ∈ P then 1 else if i ∈ N then -1 else 0
    cube3 n z ∧ total3 n z = 0 ∧ positives3 n z = s := by
  intro z
  have hcube : cube3 n z := by
    intro i; dsimp only [z]; split_ifs <;> omega
  have htot : total3 n z = 0 := by
    dsimp only [total3, z]
    have h1 : ∀ i : Fin n, (if i ∈ P then (1 : ℤ) else if i ∈ N then -1 else 0) =
        (if i ∈ P then (1 : ℤ) else 0) - (if i ∈ N then (1 : ℤ) else 0) := by
      intro i
      by_cases hp : i ∈ P
      · have hn : i ∉ N := Finset.disjoint_left.mp hdisj hp
        simp [hp, hn]
      · by_cases hn : i ∈ N <;> simp [hp, hn]
    rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_sub_distrib]
    have hSP : (∑ i : Fin n, if i ∈ P then (1 : ℤ) else 0) = (P.card : ℤ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1; congr 1; ext i; simp
    have hSN : (∑ i : Fin n, if i ∈ N then (1 : ℤ) else 0) = (N.card : ℤ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1; congr 1; ext i; simp
    rw [hSP, hSN, hP, hN]; ring
  have hpos : positives3 n z = s := by
    dsimp only [positives3, z]
    have heq : Finset.univ.filter (fun i : Fin n => 0 < if i ∈ P then (1 : ℤ) else if i ∈ N then -1 else 0) = P := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hp : i ∈ P
      · simp [hp]
      · rw [if_neg hp]; by_cases hn : i ∈ N <;> simp [hp, hn]
    rw [heq, hP]
  exact ⟨hcube, htot, hpos⟩

lemma part1_f_lt_q (n t f q : ℕ) (h2s : 2 * (t + 1) ≤ n) (hcov : covers3 n t f q) : f < q := by
  open Classical in
  obtain ⟨orders, hord⟩ := hcov
  let s := t + 1
  let P : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val < s)
  let N : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => s ≤ i.val ∧ i.val < 2 * s)
  have hP : P.card = s := by
    have hbij : P.card = (Finset.range s).card := by
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi; simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact Finset.mem_range.mpr hi
      · intro i1 _ i2 _ heq; exact Fin.ext heq
      · intro r hr; rw [Finset.mem_range] at hr
        exact ⟨⟨r, by omega⟩, by simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]; exact hr, rfl⟩
    rw [hbij, Finset.card_range]
  have hN : N.card = s := by
    have hbij : N.card = (Finset.range s).card := by
      refine Finset.card_bij (fun i _ => i.val - s) ?_ ?_ ?_
      · intro i hi; simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at hi; rw [Finset.mem_range]; omega
      · intro i1 h1 i2 h2 heq
        simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact Fin.ext (by omega)
      · intro r hr; rw [Finset.mem_range] at hr
        exact ⟨⟨s + r, by omega⟩, by simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]; omega, by dsimp only; omega⟩
    rw [hbij, Finset.card_range]
  have hdisj : Disjoint P N := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [P, N, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  let z : Fin n → ℤ := fun i => if i ∈ P then 1 else if i ∈ N then -1 else 0
  obtain ⟨hcube, htot, hpos⟩ := mk_vec_props n s P N hP hN hdisj
  have hlt := hord z hcube htot (by rw [hpos]; dsimp only [s]; omega)
  have hle : (Finset.univ.filter (fun j : Fin q => detects3 n t (orders j) z)).card ≤ q := by
    calc (Finset.univ.filter (fun j : Fin q => detects3 n t (orders j) z)).card
        ≤ (Finset.univ : Finset (Fin q)).card := Finset.card_filter_le _ _
      _ = q := by rw [Finset.card_univ, Fintype.card_fin]
  omega

lemma detects3_balanced_s_iff (n t : ℕ) (P N : Finset (Fin n)) (hP : P.card = t + 1) (hN : N.card = t + 1)
    (hdisj : Disjoint P N) (o : Fin n ≃ Fin n) :
    let z : Fin n → ℤ := fun i => if i ∈ P then 1 else if i ∈ N then -1 else 0
    detects3 n t o z →
      ∃ a b : Fin n, a ≤ b ∧
        ((∀ i ∈ P, a ≤ o.symm i ∧ o.symm i < b) ∧ (∀ i ∈ N, ¬(a ≤ o.symm i ∧ o.symm i < b)) ∨
         (∀ i ∈ N, a ≤ o.symm i ∧ o.symm i < b) ∧ (∀ i ∈ P, ¬(a ≤ o.symm i ∧ o.symm i < b))) := by
  intro z hdet
  rw [detects3_iff_ordered] at hdet
  obtain ⟨a, b, hab, hgt⟩ := hdet
  rw [pref3_sub_eq n o z a b hab] at hgt
  let Iab : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => a ≤ o.symm i ∧ o.symm i < b)
  have hsum : (∑ r : Fin n, if a ≤ r ∧ r < b then z (o r) else 0) =
      ((P ∩ Iab).card : ℤ) - ((N ∩ Iab).card : ℤ) := by
    have hre : (∑ r : Fin n, if a ≤ r ∧ r < b then z (o r) else 0) =
        ∑ i : Fin n, if i ∈ Iab then z i else 0 := by
      have h1 := Equiv.sum_comp o (fun i : Fin n => if i ∈ Iab then z i else 0)
      rw [← h1]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [Iab, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
    rw [hre]
    have hsplit : ∀ i : Fin n, (if i ∈ Iab then z i else 0) =
        (if i ∈ P ∩ Iab then (1 : ℤ) else 0) - (if i ∈ N ∩ Iab then (1 : ℤ) else 0) := by
      intro i
      by_cases hi : i ∈ Iab
      · rw [if_pos hi]; dsimp only [z]
        by_cases hp : i ∈ P
        · have hn : i ∉ N := Finset.disjoint_left.mp hdisj hp
          simp [hp, hn, hi]
        · by_cases hn : i ∈ N <;> simp [hp, hn, hi]
      · simp [hi]
    rw [Finset.sum_congr rfl (fun i _ => hsplit i), Finset.sum_sub_distrib]
    have hSP : (∑ i : Fin n, if i ∈ P ∩ Iab then (1 : ℤ) else 0) = ((P ∩ Iab).card : ℤ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; congr 1; congr 1; ext i; simp
    have hSN : (∑ i : Fin n, if i ∈ N ∩ Iab then (1 : ℤ) else 0) = ((N ∩ Iab).card : ℤ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; congr 1; congr 1; ext i; simp
    rw [hSP, hSN]
  rw [hsum] at hgt
  have hP_le : (P ∩ Iab).card ≤ t + 1 := by rw [← hP]; exact Finset.card_le_card Finset.inter_subset_left
  have hN_le : (N ∩ Iab).card ≤ t + 1 := by rw [← hN]; exact Finset.card_le_card Finset.inter_subset_left
  refine ⟨a, b, hab, ?_⟩
  by_cases hpos : (P ∩ Iab).card = t + 1 ∧ (N ∩ Iab).card = 0
  · left
    have hPsub : P ⊆ Iab := by
      have hEq : P ∩ Iab = P := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      intro i hi; rw [← hEq] at hi; exact (Finset.mem_inter.mp hi).2
    have hNemp : N ∩ Iab = ∅ := Finset.card_eq_zero.mp hpos.2
    refine ⟨fun i hi => (Finset.mem_filter.mp (hPsub hi)).2, fun i hi hmem => ?_⟩
    have : i ∈ N ∩ Iab := Finset.mem_inter.mpr ⟨hi, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmem⟩⟩
    rw [hNemp] at this; simp at this
  · right
    have hneg : (N ∩ Iab).card = t + 1 ∧ (P ∩ Iab).card = 0 := by omega
    have hNsub : N ⊆ Iab := by
      have hEq : N ∩ Iab = N := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      intro i hi; rw [← hEq] at hi; exact (Finset.mem_inter.mp hi).2
    have hPemp : P ∩ Iab = ∅ := Finset.card_eq_zero.mp hneg.2
    refine ⟨fun i hi => (Finset.mem_filter.mp (hNsub hi)).2, fun i hi hmem => ?_⟩
    have : i ∈ P ∩ Iab := Finset.mem_inter.mpr ⟨hi, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmem⟩⟩
    rw [hPemp] at this; simp at this

lemma mod_add_split (M a b : ℕ) (ha : a < M) (hb : b < M) :
    (a + b) % M = if a + b < M then a + b else a + b - M := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have h1 : a + b = (a + b - M) + M := by omega
    conv_lhs => rw [h1]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

lemma part3_count_bound (n t f q : ℕ) (h2s : 2 * (t + 1) ≤ n) (hcov : covers3 n t f q) :
    (f + 1) * Nat.choose (2 * (t + 1)) (t + 1) ≤ 2 * (t + 1) * q := by
  open Classical in
  obtain ⟨orders, hord⟩ := hcov
  let s := t + 1
  have hs_pos : 0 < s := Nat.succ_pos t
  let S0 : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val < 2 * s)
  have hS0_card : S0.card = 2 * s := by
    have hbij : S0.card = (Finset.range (2 * s)).card := by
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi; simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact Finset.mem_range.mpr hi
      · intro i1 _ i2 _ heq; exact Fin.ext heq
      · intro r hr; rw [Finset.mem_range] at hr
        exact ⟨⟨r, by omega⟩, by simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and]; exact hr, rfl⟩
    rw [hbij, Finset.card_range]
  let AllP : Finset (Finset (Fin n)) := S0.powersetCard s
  have hAllP_card : AllP.card = Nat.choose (2 * s) s := by
    rw [Finset.card_powersetCard, hS0_card]
  let mkZ : Finset (Fin n) → (Fin n → ℤ) := fun P i =>
    if i ∈ P then 1 else if i ∈ S0 \ P then -1 else 0
  have hper_P : ∀ P ∈ AllP,
      f + 1 ≤ (Finset.univ.filter (fun j : Fin q => detects3 n t (orders j) (mkZ P))).card := by
    intro P hP
    obtain ⟨hPsub, hPc⟩ := Finset.mem_powersetCard.mp hP
    have hNc : (S0 \ P).card = s := by
      rw [Finset.card_sdiff_of_subset hPsub, hS0_card, hPc]; omega
    obtain ⟨hcube, htot, hpos⟩ := mk_vec_props n s P (S0 \ P) hPc hNc Finset.disjoint_sdiff
    have hlt := hord (mkZ P) hcube htot (by rw [hpos]; dsimp only [s]; omega)
    omega
  have hper_o : ∀ o : Fin n ≃ Fin n,
      (AllP.filter (fun P => detects3 n t o (mkZ P))).card ≤ 2 * s := by
    intro o
    let R : Finset (Fin n) := Finset.univ.filter (fun r : Fin n => o r ∈ S0)
    have hR_card : R.card = 2 * s := by
      have hbij : R.card = S0.card := by
        refine Finset.card_bij (fun r _ => o r) ?_ ?_ ?_
        · intro r hr; exact (Finset.mem_filter.mp hr).2
        · intro r1 _ r2 _ heq; exact o.injective heq
        · intro x hx; exact ⟨o.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hx⟩, Equiv.apply_symm_apply o x⟩
      rw [hbij, hS0_card]
    let emb : Fin (2 * s) ≃o R := R.orderIsoOfFin hR_card
    let cycArc : Fin (2 * s) → Finset (Fin n) := fun start =>
      (Finset.range s).image (fun d => o (emb ⟨(start.val + d) % (2 * s), Nat.mod_lt _ (by omega)⟩).1)
    have hsub : AllP.filter (fun P => detects3 n t o (mkZ P)) ⊆ Finset.univ.image cycArc := by
      intro P hPmem
      obtain ⟨hPAll, hdet⟩ := Finset.mem_filter.mp hPmem
      obtain ⟨hPsub, hPc⟩ := Finset.mem_powersetCard.mp hPAll
      have hNc : (S0 \ P).card = s := by
        rw [Finset.card_sdiff_of_subset hPsub, hS0_card, hPc]; omega
      obtain ⟨a, b, hab, hcases⟩ := detects3_balanced_s_iff n t P (S0 \ P) hPc hNc Finset.disjoint_sdiff o hdet
      have hinterval_eq : ∀ Q : Finset (Fin n), Q ⊆ S0 → Q.card = s →
          (∀ i ∈ Q, a ≤ o.symm i ∧ o.symm i < b) →
          (∀ i ∈ S0 \ Q, ¬(a ≤ o.symm i ∧ o.symm i < b)) →
          ∃ st : Fin (2 * s), Q = cycArc st := by
        intro Q hQsub hQc hin hout
        let Idx : Finset (Fin (2 * s)) := Finset.univ.filter (fun k : Fin (2 * s) => o (emb k).1 ∈ Q)
        have hIdx_card : Idx.card = s := by
          have hbij : Idx.card = Q.card := by
            refine Finset.card_bij (fun k _ => o (emb k).1) ?_ ?_ ?_
            · intro k hk; exact (Finset.mem_filter.mp hk).2
            · intro k1 _ k2 _ heq
              exact emb.injective (Subtype.ext (o.injective heq))
            · intro x hx
              have hxR : o.symm x ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hQsub hx⟩
              refine ⟨emb.symm ⟨o.symm x, hxR⟩, ?_, ?_⟩
              · simp only [Idx, Finset.mem_filter, Finset.mem_univ, true_and]
                have := congrArg Subtype.val (emb.apply_symm_apply ⟨o.symm x, hxR⟩)
                dsimp only at this; rw [this, Equiv.apply_symm_apply]; exact hx
              · have := congrArg Subtype.val (emb.apply_symm_apply ⟨o.symm x, hxR⟩)
                dsimp only at this; rw [this, Equiv.apply_symm_apply]
          rw [hbij, hQc]
        have hIdx_ne : Idx.Nonempty := Finset.card_pos.mp (by omega)
        let kmin : Fin (2 * s) := Idx.min' hIdx_ne
        have hkmin_mem : kmin ∈ Idx := Finset.min'_mem Idx hIdx_ne
        have hkmin_le : ∀ k ∈ Idx, kmin ≤ k := fun k hk => Finset.min'_le Idx k hk
        have hIdx_convex : ∀ k1 ∈ Idx, ∀ k2 ∈ Idx, ∀ k : Fin (2 * s), k1 ≤ k → k ≤ k2 → k ∈ Idx := by
          intro k1 hk1 k2 hk2 k h1 h2
          have hQ1 : o (emb k1).1 ∈ Q := (Finset.mem_filter.mp hk1).2
          have hQ2 : o (emb k2).1 ∈ Q := (Finset.mem_filter.mp hk2).2
          have h1ab := hin _ hQ1
          have h2ab := hin _ hQ2
          simp only [Equiv.symm_apply_apply] at h1ab h2ab
          have he1 : (emb k1).1 ≤ (emb k).1 := emb.monotone h1
          have he2 : (emb k).1 ≤ (emb k2).1 := emb.monotone h2
          have hkab : a ≤ (emb k).1 ∧ (emb k).1 < b := ⟨le_trans h1ab.1 he1, lt_of_le_of_lt he2 h2ab.2⟩
          simp only [Idx, Finset.mem_filter, Finset.mem_univ, true_and]
          by_contra hnotQ
          have hS0k : o (emb k).1 ∈ S0 := (Finset.mem_filter.mp (emb k).2).2
          have hdiff : o (emb k).1 ∈ S0 \ Q := Finset.mem_sdiff.mpr ⟨hS0k, hnotQ⟩
          have := hout _ hdiff
          simp only [Equiv.symm_apply_apply] at this
          exact this hkab
        let kmax : Fin (2 * s) := Idx.max' hIdx_ne
        have hkmax_mem : kmax ∈ Idx := Finset.max'_mem Idx hIdx_ne
        have hIcc : Idx = Finset.Icc kmin kmax := by
          ext k
          simp only [Finset.mem_Icc]
          constructor
          · intro hk; exact ⟨Finset.min'_le Idx k hk, Finset.le_max' Idx k hk⟩
          · rintro ⟨h1, h2⟩; exact hIdx_convex kmin hkmin_mem kmax hkmax_mem k h1 h2
        have hcard_Icc : (Finset.Icc kmin kmax).card = kmax.val + 1 - kmin.val := by
          have hbij : (Finset.Icc kmin kmax).card = (Finset.Icc kmin.val kmax.val).card := by
            refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
            · intro x hx; rw [Finset.mem_Icc] at hx ⊢; exact hx
            · intro x1 _ x2 _ heq; exact Fin.ext heq
            · intro r hr; rw [Finset.mem_Icc] at hr
              exact ⟨⟨r, lt_of_le_of_lt hr.2 kmax.isLt⟩, Finset.mem_Icc.mpr hr, rfl⟩
          rw [hbij, Nat.card_Icc]
        have hkmin_le_max : kmin.val ≤ kmax.val := Finset.min'_le Idx kmax hkmax_mem
        have hlen : kmax.val + 1 - kmin.val = s := by rw [← hcard_Icc, ← hIcc, hIdx_card]
        have hbound : kmin.val + s ≤ 2 * s := by have := kmax.isLt; omega
        refine ⟨kmin, ?_⟩
        ext x
        simp only [cycArc, Finset.mem_image, Finset.mem_range]
        constructor
        · intro hxQ
          have hxR : o.symm x ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hQsub hxQ⟩
          let k : Fin (2 * s) := emb.symm ⟨o.symm x, hxR⟩
          have hkx : o (emb k).1 = x := by
            have := congrArg Subtype.val (emb.apply_symm_apply ⟨o.symm x, hxR⟩)
            dsimp only [k]; rw [this, Equiv.apply_symm_apply]
          have hkIdx : k ∈ Idx := Finset.mem_filter.mpr ⟨Finset.mem_univ k, by rw [hkx]; exact hxQ⟩
          rw [hIcc, Finset.mem_Icc] at hkIdx
          refine ⟨k.val - kmin.val, by omega, ?_⟩
          have hfin : (⟨(kmin.val + (k.val - kmin.val)) % (2 * s), Nat.mod_lt _ (by omega)⟩ : Fin (2 * s)) = k := by
            apply Fin.ext; dsimp only
            rw [show kmin.val + (k.val - kmin.val) = k.val by omega, Nat.mod_eq_of_lt k.isLt]
          rw [hfin, hkx]
        · rintro ⟨d, hd, rfl⟩
          let k : Fin (2 * s) := ⟨(kmin.val + d) % (2 * s), Nat.mod_lt _ (by omega)⟩
          have hkval : k.val = kmin.val + d := Nat.mod_eq_of_lt (by omega)
          have hkIcc : k ∈ Finset.Icc kmin kmax := by
            rw [Finset.mem_Icc]; exact ⟨by show kmin.val ≤ k.val; omega, by show k.val ≤ kmax.val; omega⟩
          rw [← hIcc] at hkIcc
          exact (Finset.mem_filter.mp hkIcc).2
      rcases hcases with ⟨hPin, hNout⟩ | ⟨hNin, hPout⟩
      · obtain ⟨st, hst⟩ := hinterval_eq P hPsub hPc hPin hNout
        exact Finset.mem_image.mpr ⟨st, Finset.mem_univ st, hst.symm⟩
      · have hNsub : S0 \ P ⊆ S0 := Finset.sdiff_subset
        have hS0diff : S0 \ (S0 \ P) = P := Finset.sdiff_sdiff_eq_self hPsub
        obtain ⟨st, hst⟩ := hinterval_eq (S0 \ P) hNsub hNc hNin (by rw [hS0diff]; exact hPout)
        let st' : Fin (2 * s) := ⟨(st.val + s) % (2 * s), Nat.mod_lt _ (by omega)⟩
        have hcompl : cycArc st' = P := by
          have hdisj_arcs : Disjoint (cycArc st) (cycArc st') := by
            rw [Finset.disjoint_left]; intro x hx1 hx2
            obtain ⟨d1, hd1, rfl⟩ := Finset.mem_image.mp hx1
            obtain ⟨d2, hd2, heq⟩ := Finset.mem_image.mp hx2
            rw [Finset.mem_range] at hd1 hd2
            have heq' : ((st'.val + d2) % (2 * s)) = ((st.val + d1) % (2 * s)) :=
              congrArg Fin.val (emb.injective (Subtype.ext (o.injective heq)))
            dsimp only [st'] at heq'
            have hst_lt := st.isLt
            have hmod1 := mod_add_split (2 * s) st.val d1 st.isLt (by omega)
            have hmod_st' : st'.val = if st.val + s < 2 * s then st.val + s else st.val + s - 2 * s :=
              mod_add_split (2 * s) st.val s st.isLt (by omega)
            have hmod2 := mod_add_split (2 * s) st'.val d2 st'.isLt (by omega)
            rw [hmod1, hmod2] at heq'
            split_ifs at heq' <;> split_ifs at hmod_st' <;> omega
          have hsub_S0 : cycArc st' ⊆ S0 := by
            intro x hx
            obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hx
            exact (Finset.mem_filter.mp (emb _).2).2
          have hsub_P : cycArc st' ⊆ P := by
            intro x hx
            have hxS0 := hsub_S0 hx
            by_contra hnotP
            have hxN : x ∈ S0 \ P := Finset.mem_sdiff.mpr ⟨hxS0, hnotP⟩
            rw [hst] at hxN
            exact Finset.disjoint_left.mp hdisj_arcs hxN hx
          have hcard_st' : (cycArc st').card = s := by
            dsimp only [cycArc]
            rw [Finset.card_image_of_injOn, Finset.card_range]
            intro d1 hd1 d2 hd2 heq
            rw [Finset.mem_coe, Finset.mem_range] at hd1 hd2
            have heq' : (st'.val + d1) % (2 * s) = (st'.val + d2) % (2 * s) :=
              congrArg Fin.val (emb.injective (Subtype.ext (o.injective heq)))
            have hm1 := mod_add_split (2 * s) st'.val d1 st'.isLt (by omega)
            have hm2 := mod_add_split (2 * s) st'.val d2 st'.isLt (by omega)
            rw [hm1, hm2] at heq'
            split_ifs at heq' <;> omega
          exact Finset.eq_of_subset_of_card_le hsub_P (by omega)
        exact Finset.mem_image.mpr ⟨st', Finset.mem_univ st', hcompl⟩
    calc (AllP.filter (fun P => detects3 n t o (mkZ P))).card
        ≤ (Finset.univ.image cycArc).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin (2 * s))).card := Finset.card_image_le
      _ = 2 * s := by rw [Finset.card_univ, Fintype.card_fin]
  have hdouble : ∑ P ∈ AllP, (Finset.univ.filter (fun j : Fin q => detects3 n t (orders j) (mkZ P))).card =
      ∑ j : Fin q, (AllP.filter (fun P => detects3 n t (orders j) (mkZ P))).card := by
    have hL : ∑ P ∈ AllP, (Finset.univ.filter (fun j : Fin q => detects3 n t (orders j) (mkZ P))).card =
        ∑ P ∈ AllP, ∑ j : Fin q, if detects3 n t (orders j) (mkZ P) then 1 else 0 := by
      refine Finset.sum_congr rfl fun P _ => by rw [Finset.card_filter]
    have hR : ∑ j : Fin q, (AllP.filter (fun P => detects3 n t (orders j) (mkZ P))).card =
        ∑ j : Fin q, ∑ P ∈ AllP, if detects3 n t (orders j) (mkZ P) then 1 else 0 := by
      refine Finset.sum_congr rfl fun j _ => by rw [Finset.card_filter]
    rw [hL, hR, Finset.sum_comm]
  have hLB : (f + 1) * Nat.choose (2 * s) s ≤
      ∑ P ∈ AllP, (Finset.univ.filter (fun j : Fin q => detects3 n t (orders j) (mkZ P))).card := by
    calc (f + 1) * Nat.choose (2 * s) s
        = ∑ _P ∈ AllP, (f + 1) := by rw [Finset.sum_const, hAllP_card, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ P ∈ AllP, (Finset.univ.filter (fun j : Fin q => detects3 n t (orders j) (mkZ P))).card :=
          Finset.sum_le_sum hper_P
  have hUB : ∑ j : Fin q, (AllP.filter (fun P => detects3 n t (orders j) (mkZ P))).card ≤ 2 * s * q := by
    calc ∑ j : Fin q, (AllP.filter (fun P => detects3 n t (orders j) (mkZ P))).card
        ≤ ∑ _j : Fin q, (2 * s) := Finset.sum_le_sum fun j _ => hper_o (orders j)
      _ = 2 * s * q := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm]
  dsimp only [s] at hLB hUB
  omega

lemma sep_from_interval (n : ℕ) (o : Fin n ≃ Fin n) (u v : Fin n) (P N : Finset (Fin n))
    (huP : u ∈ P) (hvN : v ∈ N) (a b : Fin n) (hab : a ≤ b)
    (hcases : ((∀ i ∈ P, a ≤ o.symm i ∧ o.symm i < b) ∧ (∀ i ∈ N, ¬(a ≤ o.symm i ∧ o.symm i < b))) ∨
              ((∀ i ∈ N, a ≤ o.symm i ∧ o.symm i < b) ∧ (∀ i ∈ P, ¬(a ≤ o.symm i ∧ o.symm i < b)))) :
    let rk : Fin n → ℕ := fun w => ((o.symm w).val + n - (o.symm u).val) % n
    ∃ α β : ℕ, 0 < α ∧ α ≤ rk v ∧ rk v < β ∧ β ≤ n ∧
      (∀ w ∈ N, α ≤ rk w ∧ rk w < β) ∧
      (∀ w ∈ P, rk w < α ∨ β ≤ rk w) := by
  intro rk
  let u0 := (o.symm u).val
  have hu0 : u0 < n := (o.symm u).isLt
  have hrk : ∀ w : Fin n, rk w =
      if u0 ≤ (o.symm w).val then (o.symm w).val - u0 else (o.symm w).val + n - u0 := by
    intro w; dsimp only [rk, u0]
    have hw := (o.symm w).isLt
    split_ifs with h
    · rw [show (o.symm w).val + n - (o.symm u).val = ((o.symm w).val - (o.symm u).val) + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  rcases hcases with ⟨hPin, hNout⟩ | ⟨hNin, hPout⟩
  · have hu_in := hPin u huP
    have hv_out := hNout v hvN
    have hu_le : a.val ≤ u0 := hu_in.1
    have hu_lt : u0 < b.val := hu_in.2
    refine ⟨b.val - u0, a.val + n - u0, by omega, ?_, ?_, by omega, ?_, ?_⟩
    · rw [hrk v]; have := (o.symm v).isLt; have : ¬(a.val ≤ (o.symm v).val ∧ (o.symm v).val < b.val) := hv_out; split_ifs <;> omega
    · rw [hrk v]; have := (o.symm v).isLt; have : ¬(a.val ≤ (o.symm v).val ∧ (o.symm v).val < b.val) := hv_out; split_ifs <;> omega
    · intro w hw; have hwo : ¬(a.val ≤ (o.symm w).val ∧ (o.symm w).val < b.val) := hNout w hw
      rw [hrk w]; have := (o.symm w).isLt; split_ifs <;> omega
    · intro w hw; have hwi : a.val ≤ (o.symm w).val ∧ (o.symm w).val < b.val := hPin w hw
      rw [hrk w]; have := (o.symm w).isLt; split_ifs <;> omega
  · have hu_out : ¬(a.val ≤ u0 ∧ u0 < b.val) := hPout u huP
    have hv_in : a.val ≤ (o.symm v).val ∧ (o.symm v).val < b.val := hNin v hvN
    by_cases hua : u0 < a.val
    · refine ⟨a.val - u0, b.val - u0, by omega, ?_, ?_, by have := b.isLt; omega, ?_, ?_⟩
      · rw [hrk v]; have := (o.symm v).isLt; split_ifs <;> omega
      · rw [hrk v]; have := (o.symm v).isLt; split_ifs <;> omega
      · intro w hw; have hwi : a.val ≤ (o.symm w).val ∧ (o.symm w).val < b.val := hNin w hw
        rw [hrk w]; have := (o.symm w).isLt; split_ifs <;> omega
      · intro w hw; have hwo : ¬(a.val ≤ (o.symm w).val ∧ (o.symm w).val < b.val) := hPout w hw
        rw [hrk w]; have := (o.symm w).isLt; split_ifs <;> omega
    · have hbu : b.val ≤ u0 := by omega
      refine ⟨a.val + n - u0, b.val + n - u0, by omega, ?_, ?_, by omega, ?_, ?_⟩
      · rw [hrk v]; have := (o.symm v).isLt; split_ifs <;> omega
      · rw [hrk v]; have := (o.symm v).isLt; split_ifs <;> omega
      · intro w hw; have hwi : a.val ≤ (o.symm w).val ∧ (o.symm w).val < b.val := hNin w hw
        rw [hrk w]; have := (o.symm w).isLt; split_ifs <;> omega
      · intro w hw; have hwo : ¬(a.val ≤ (o.symm w).val ∧ (o.symm w).val < b.val) := hPout w hw
        rw [hrk w]; have := (o.symm w).isLt; split_ifs <;> omega

lemma exists_disj_pairs_same_fiber {n m : ℕ} (path : Fin n → (Fin m → Bool)) (S : Finset (Fin n)) :
    ∃ L : List (Fin n × Fin n),
      S.card ≤ 2 * L.length + 2 ^ m ∧
      (∀ p ∈ L, p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧ path p.1 = path p.2) ∧
      L.Pairwise (fun a b => a.1 ≠ b.1 ∧ a.1 ≠ b.2 ∧ a.2 ≠ b.1 ∧ a.2 ≠ b.2) := by
  have hgen : ∀ (sz : ℕ) (S : Finset (Fin n)), S.card ≤ sz →
      ∃ L : List (Fin n × Fin n),
        S.card ≤ 2 * L.length + 2 ^ m ∧
        (∀ p ∈ L, p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧ path p.1 = path p.2) ∧
        L.Pairwise (fun a b => a.1 ≠ b.1 ∧ a.1 ≠ b.2 ∧ a.2 ≠ b.1 ∧ a.2 ≠ b.2) := by
    intro sz
    induction sz with
    | zero =>
      intro S hS
      have hempty : S.card = 0 := by omega
      exact ⟨[], by rw [hempty]; exact Nat.zero_le _, fun _ h => by simp at h, List.Pairwise.nil⟩
    | succ sz ih =>
      intro S hS
      by_cases hle : S.card ≤ 2 ^ m
      · exact ⟨[], by omega, fun _ h => by simp at h, List.Pairwise.nil⟩
      · have hcard_B : Fintype.card (Fin m → Bool) = 2 ^ m := by simp
        have hnot_inj : ¬ Set.InjOn path (S : Set (Fin n)) := by
          intro hinj
          have hle1 : S.card ≤ (Finset.univ : Finset (Fin m → Bool)).card := by
            rw [← Finset.card_image_of_injOn hinj]
            exact Finset.card_le_univ _
          rw [Finset.card_univ, hcard_B] at hle1; omega
        unfold Set.InjOn at hnot_inj
        push_neg at hnot_inj
        obtain ⟨x, hx, y, hy, hpxy, hxy⟩ := hnot_inj
        rw [Finset.mem_coe] at hx hy
        let S' := S \ {x, y}
        have hS'_card : S'.card = S.card - 2 := by
          have hsub : ({x, y} : Finset (Fin n)) ⊆ S := by
            intro w hw; rw [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption
          rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair hxy]
        have hS'_le : S'.card ≤ sz := by omega
        obtain ⟨L', hlen', hmem', hpw'⟩ := ih S' hS'_le
        refine ⟨(x, y) :: L', by simp only [List.length_cons]; omega, ?_, ?_⟩
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact ⟨hx, hy, hxy, hpxy⟩
          · obtain ⟨h1, h2, h3, h4⟩ := hmem' p hp'
            exact ⟨(Finset.mem_sdiff.mp h1).1, (Finset.mem_sdiff.mp h2).1, h3, h4⟩
        · refine List.Pairwise.cons ?_ hpw'
          intro b hb
          obtain ⟨hb1, hb2, _, _⟩ := hmem' b hb
          have hb1' := (Finset.mem_sdiff.mp hb1).2
          have hb2' := (Finset.mem_sdiff.mp hb2).2
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb1' hb2'
          exact ⟨Ne.symm hb1'.1, Ne.symm hb2'.1, Ne.symm hb1'.2, Ne.symm hb2'.2⟩
  exact hgen S.card S le_rfl

lemma card_filter_ge_fin (q f : ℕ) (hfq : f < q) :
    (Finset.univ.filter (fun j : Fin q => q - f ≤ j.val)).card = f := by
  have hbij : (Finset.univ.filter (fun j : Fin q => q - f ≤ j.val)).card = (Finset.range f).card := by
    refine Finset.card_bij (fun j _ => j.val - (q - f)) ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; rw [Finset.mem_range]; omega
    · intro j1 h1 j2 h2 heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact Fin.ext (by omega)
    · intro r hr; rw [Finset.mem_range] at hr
      exact ⟨⟨(q - f) + r, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega, by dsimp only; omega⟩
  rw [hbij, Finset.card_range]

lemma part2_n_bound (n t f q : ℕ) (ht : 2 ≤ t) (h2s : 2 * (t + 1) ≤ n) (hcov : covers3 n t f q) :
    n ≤ 2 + 3 * 2 ^ (q - f) := by
  have hfq : f < q := part1_f_lt_q n t f q h2s hcov
  obtain ⟨orders, hord⟩ := hcov
  by_contra hgt
  push_neg at hgt
  let m := q - f
  have hm_pos : 0 < m := by omega
  let u : Fin n := ⟨0, by omega⟩
  let v : Fin n := ⟨1, by omega⟩
  have huv : u ≠ v := by intro h; have := congrArg Fin.val h; dsimp only [u, v] at this; omega
  let Rest : Finset (Fin n) := Finset.univ \ {u, v}
  have hRest_card : Rest.card = n - 2 := by
    have hsub : ({u, v} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_fin, Finset.card_pair huv]
  let rank : Fin m → Fin n → ℕ := fun j w =>
    (((orders ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le q f)⟩).symm w).val + n -
      ((orders ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le q f)⟩).symm u).val) % n
  have hrank_lt : ∀ j w, rank j w < n := fun j w => Nat.mod_lt _ (by omega)
  have hrank_inj : ∀ j w1 w2, rank j w1 = rank j w2 → w1 = w2 := by
    intro j w1 w2 heq
    let o := orders ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le q f)⟩
    have h1 := (o.symm w1).isLt; have h2 := (o.symm w2).isLt; have hu := (o.symm u).isLt
    have hm1 : rank j w1 = if (o.symm u).val ≤ (o.symm w1).val then (o.symm w1).val - (o.symm u).val
        else (o.symm w1).val + n - (o.symm u).val := by
      change ((o.symm w1).val + n - (o.symm u).val) % n = _
      split_ifs with h
      · rw [show (o.symm w1).val + n - (o.symm u).val = ((o.symm w1).val - (o.symm u).val) + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · exact Nat.mod_eq_of_lt (by omega)
    have hm2 : rank j w2 = if (o.symm u).val ≤ (o.symm w2).val then (o.symm w2).val - (o.symm u).val
        else (o.symm w2).val + n - (o.symm u).val := by
      change ((o.symm w2).val + n - (o.symm u).val) % n = _
      split_ifs with h
      · rw [show (o.symm w2).val + n - (o.symm u).val = ((o.symm w2).val - (o.symm u).val) + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · exact Nat.mod_eq_of_lt (by omega)
    rw [hm1, hm2] at heq
    exact o.symm.injective (Fin.ext (by split_ifs at heq <;> omega))
  have hrank_u : ∀ j, rank j u = 0 := by
    intro j; dsimp only [rank]
    have hu := ((orders ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le q f)⟩).symm u).isLt
    rw [show ((orders ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le q f)⟩).symm u).val + n -
      ((orders ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le q f)⟩).symm u).val = n by omega, Nat.mod_self]
  have hrank_v_pos : ∀ j, 0 < rank j v := by
    intro j
    have hne : rank j v ≠ rank j u := fun h => huv (hrank_inj j v u h).symm
    rw [hrank_u j] at hne; omega
  let path : Fin n → (Fin m → Bool) := fun w j => decide (rank j w < rank j v)
  obtain ⟨L, hL_len, hL_mem, hL_pw⟩ := exists_disj_pairs_same_fiber path Rest
  have hL_gt : 2 ^ m < L.length := by
    have hgt' : 2 + 3 * 2 ^ m < n := hgt
    omega
  let ori : Fin n × Fin n → (Fin m → Bool) := fun p j =>
    if path p.1 j then decide (rank j p.1 < rank j p.2) else decide (rank j p.2 < rank j p.1)
  have hdup_ori : ∃ i1 i2 : Fin L.length, i1 < i2 ∧ ori (L.get i1) = ori (L.get i2) := by
    have hcard_B : Fintype.card (Fin m → Bool) = 2 ^ m := by simp
    have hlt : Fintype.card (Fin m → Bool) < Fintype.card (Fin L.length) := by
      rw [hcard_B, Fintype.card_fin]; exact hL_gt
    obtain ⟨i1, i2, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin L.length => ori (L.get i)) hlt
    rcases lt_or_gt_of_ne hne with h1 | h2
    · exact ⟨i1, i2, h1, heq⟩
    · exact ⟨i2, i1, h2, heq.symm⟩
  obtain ⟨i1, i2, hi12, hori_eq⟩ := hdup_ori
  let x1 := (L.get i1).1; let y1 := (L.get i1).2
  let x2 := (L.get i2).1; let y2 := (L.get i2).2
  have hm1 := hL_mem (L.get i1) (List.get_mem L i1)
  have hm2 := hL_mem (L.get i2) (List.get_mem L i2)
  have hpw12 := List.pairwise_iff_get.mp hL_pw i1 i2 hi12
  have hne_uv : ∀ w ∈ Rest, w ≠ u ∧ w ≠ v := by
    intro w hw; have := (Finset.mem_sdiff.mp hw).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this; exact this
  have hx1_uv := hne_uv x1 hm1.1; have hy1_uv := hne_uv y1 hm1.2.1
  have hx2_uv := hne_uv x2 hm2.1; have hy2_uv := hne_uv y2 hm2.2.1
  let P0 : Finset (Fin n) := {u, x1, y2}
  let N0 : Finset (Fin n) := {v, y1, x2}
  have hP0_card : P0.card = 3 := by
    dsimp only [P0]
    rw [Finset.card_insert_of_notMem, Finset.card_pair]
    · exact hpw12.2.1
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨Ne.symm hx1_uv.1, Ne.symm hy2_uv.1⟩
  have hN0_card : N0.card = 3 := by
    dsimp only [N0]
    rw [Finset.card_insert_of_notMem, Finset.card_pair]
    · exact hpw12.2.2.1
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨Ne.symm hy1_uv.2, Ne.symm hx2_uv.2⟩
  have hdisj0 : Disjoint P0 N0 := by
    rw [Finset.disjoint_left]; intro w h1 h2
    simp only [P0, N0, Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h
    · exact huv h
    · exact hy1_uv.1 h.symm
    · exact hx2_uv.1 h.symm
    · exact hx1_uv.2 h
    · exact hm1.2.2.1 h
    · exact hpw12.1 h
    · exact hy2_uv.2 h
    · exact hpw12.2.2.2 h.symm
    · exact hm2.2.2.1 h.symm
  let Rem : Finset (Fin n) := Finset.univ \ (P0 ∪ N0)
  have hRem_card : Rem.card = n - 6 := by
    have hsub : P0 ∪ N0 ⊆ Finset.univ := Finset.subset_univ _
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_fin,
        Finset.card_union_of_disjoint hdisj0, hP0_card, hN0_card]
  let s := t + 1
  have hpad_le : 2 * (s - 3) ≤ Rem.card := by omega
  obtain ⟨P1, hP1_sub, hP1_card⟩ := Finset.exists_subset_card_eq (show s - 3 ≤ Rem.card by omega)
  have hRem1_card : (Rem \ P1).card = Rem.card - (s - 3) := by
    rw [Finset.card_sdiff_of_subset hP1_sub, hP1_card]
  obtain ⟨N1, hN1_sub, hN1_card⟩ := Finset.exists_subset_card_eq (show s - 3 ≤ (Rem \ P1).card by omega)
  let P := P0 ∪ P1
  let N := N0 ∪ N1
  have hdisj_P0_P1 : Disjoint P0 P1 := by
    rw [Finset.disjoint_left]; intro w h1 h2
    have := (Finset.mem_sdiff.mp (hP1_sub h2)).2
    exact this (Finset.mem_union_left N0 h1)
  have hdisj_N0_N1 : Disjoint N0 N1 := by
    rw [Finset.disjoint_left]; intro w h1 h2
    have := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hN1_sub h2)).1).2
    exact this (Finset.mem_union_right P0 h1)
  have hP_card : P.card = s := by
    rw [Finset.card_union_of_disjoint hdisj_P0_P1, hP0_card, hP1_card]; omega
  have hN_card : N.card = s := by
    rw [Finset.card_union_of_disjoint hdisj_N0_N1, hN0_card, hN1_card]; omega
  have hdisj_PN : Disjoint P N := by
    rw [Finset.disjoint_left]; intro w h1 h2
    rcases Finset.mem_union.mp h1 with h1 | h1 <;> rcases Finset.mem_union.mp h2 with h2 | h2
    · exact Finset.disjoint_left.mp hdisj0 h1 h2
    · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hN1_sub h2)).1).2 (Finset.mem_union_left N0 h1)
    · exact (Finset.mem_sdiff.mp (hP1_sub h1)).2 (Finset.mem_union_right P0 h2)
    · exact (Finset.mem_sdiff.mp (hN1_sub h2)).2 h1
  let z : Fin n → ℤ := fun i => if i ∈ P then 1 else if i ∈ N then -1 else 0
  obtain ⟨hcube, htot, hpos⟩ := mk_vec_props n s P N hP_card hN_card hdisj_PN
  have hno_det : ∀ j : Fin m, ¬ detects3 n t (orders ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le q f)⟩) z := by
    intro j hdet
    let o := orders ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le q f)⟩
    obtain ⟨a, b, hab, hcases⟩ := detects3_balanced_s_iff n t P N hP_card hN_card hdisj_PN o hdet
    have huP : u ∈ P := Finset.mem_union_left P1 (by simp [P0])
    have hx1P : x1 ∈ P := Finset.mem_union_left P1 (by simp [P0])
    have hy2P : y2 ∈ P := Finset.mem_union_left P1 (by simp [P0])
    have hvN : v ∈ N := Finset.mem_union_left N1 (by simp [N0])
    have hy1N : y1 ∈ N := Finset.mem_union_left N1 (by simp [N0])
    have hx2N : x2 ∈ N := Finset.mem_union_left N1 (by simp [N0])
    obtain ⟨α, β, _, hαv, hvβ, _, hN_in, hP_out⟩ :=
      sep_from_interval n o u v P N huP hvN a b hab hcases
    have hdir : ∀ p ∈ P, ∀ r ∈ N, path p j = path r j →
        if path p j then rank j p < rank j r else rank j r < rank j p := by
      intro p hp r hr hpeq
      have hpo : rank j p < α ∨ β ≤ rank j p := hP_out p hp
      have hri : α ≤ rank j r ∧ rank j r < β := hN_in r hr
      have hαv' : α ≤ rank j v := hαv
      have hvβ' : rank j v < β := hvβ
      split_ifs with hp_t
      · have hpl : rank j p < rank j v := of_decide_eq_true hp_t
        have hrl : rank j r < rank j v := of_decide_eq_true (hpeq.symm.trans hp_t)
        omega
      · have hp_f : path p j = false := Bool.eq_false_iff.mpr hp_t
        have hpl : ¬ rank j p < rank j v := of_decide_eq_false hp_f
        have hrl : ¬ rank j r < rank j v := of_decide_eq_false (hpeq.symm.trans hp_f)
        omega
    have h1 := hdir x1 hx1P y1 hy1N (congrFun hm1.2.2.2 j)
    have h2 := hdir y2 hy2P x2 hx2N (congrFun hm2.2.2.2.symm j)
    have hori1 : ori (L.get i1) j = true := by
      dsimp only [ori, x1, y1] at h1 ⊢
      split_ifs with hp
      · rw [if_pos hp] at h1; exact decide_eq_true h1
      · rw [if_neg hp] at h1; exact decide_eq_true h1
    have hori2 : ori (L.get i2) j = false := by
      have hp2eq : path y2 j = path x2 j := congrFun hm2.2.2.2.symm j
      dsimp only [ori, x2, y2] at h2 hp2eq ⊢
      rw [hp2eq] at h2
      split_ifs with hp
      · rw [if_pos hp] at h2; exact decide_eq_false (not_lt.mpr (le_of_lt h2))
      · rw [if_neg hp] at h2; exact decide_eq_false (not_lt.mpr (le_of_lt h2))
    have heqj := congrFun hori_eq j
    rw [hori1, hori2] at heqj
    cases heqj
  have hdet_card := hord z hcube htot (by rw [hpos]; exact Nat.lt_succ_self t)
  have hsub_f : (@Finset.filter (Fin q) (fun j : Fin q => detects3 n t (orders j) z)
      (Classical.decPred _) Finset.univ) ⊆
      Finset.univ.filter (fun j : Fin q => q - f ≤ j.val) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    by_contra hlt
    exact hno_det ⟨j.val, Nat.lt_of_not_ge hlt⟩ hj
  have hle_f := Finset.card_le_card hsub_f
  rw [card_filter_ge_fin q f hfq] at hle_f
  exact absurd (lt_of_lt_of_le hdet_card hle_f) (lt_irrefl f)

lemma choose_le_central (s p : ℕ) (hp : p ≤ 2 * s) :
    Nat.choose (2 * s) p ≤ Nat.choose (2 * s) s := by
  have hmono : ∀ a : ℕ, a ≤ s → Nat.choose (2 * s) a ≤ Nat.choose (2 * s) s := by
    intro a ha
    have hstep : ∀ k : ℕ, k < s → Nat.choose (2 * s) k ≤ Nat.choose (2 * s) (k + 1) := by
      intro k hk
      have h1 : (k + 1) * Nat.choose (2 * s) (k + 1) = (2 * s - k) * Nat.choose (2 * s) k := by
        have := Nat.choose_succ_right_eq (2 * s) k
        linarith
      have h2 : k + 1 ≤ 2 * s - k := by omega
      have h3 : (k + 1) * Nat.choose (2 * s) k ≤ (k + 1) * Nat.choose (2 * s) (k + 1) := by
        calc (k + 1) * Nat.choose (2 * s) k
            ≤ (2 * s - k) * Nat.choose (2 * s) k := Nat.mul_le_mul_right _ h2
          _ = (k + 1) * Nat.choose (2 * s) (k + 1) := h1.symm
      exact Nat.le_of_mul_le_mul_left h3 (Nat.succ_pos k)
    have hadd : ∀ d : ℕ, a + d ≤ s → Nat.choose (2 * s) a ≤ Nat.choose (2 * s) (a + d) := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have h1 := ih (by omega)
        have h2 := hstep (a + d) (by omega)
        exact le_trans h1 h2
    have h := hadd (s - a) (by omega)
    rwa [show a + (s - a) = s by omega] at h
  by_cases hps : p ≤ s
  · exact hmono p hps
  · rw [← Nat.choose_symm hp]
    exact hmono (2 * s - p) (by omega)

lemma choose_le_two_pow (n k : ℕ) : Nat.choose n k ≤ 2 ^ n := by
  by_cases hk : k ≤ n
  · rw [← Nat.sum_range_choose n]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _

lemma choose_le_pow (n r : ℕ) : Nat.choose n r ≤ n ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 : (r + 1) * Nat.choose n (r + 1) = (n - r) * Nat.choose n r := by
      have := Nat.choose_succ_right_eq n r
      linarith
    have h2 : (r + 1) * Nat.choose n (r + 1) ≤ (r + 1) * (n * n ^ r) := by
      calc (r + 1) * Nat.choose n (r + 1)
          = (n - r) * Nat.choose n r := h1
        _ ≤ n * n ^ r := Nat.mul_le_mul (Nat.sub_le n r) ih
        _ ≤ (r + 1) * (n * n ^ r) := Nat.le_mul_of_pos_left _ (Nat.succ_pos r)
    have h3 : Nat.choose n (r + 1) ≤ n * n ^ r := Nat.le_of_mul_le_mul_left h2 (Nat.succ_pos r)
    rw [pow_succ']; exact h3

lemma one_sub_inv_pow_le_half (C : ℕ) (hC : 1 ≤ C) :
    (1 - (1 : ℚ) / (C : ℚ)) ^ C ≤ (1 : ℚ) / 2 := by
  by_cases hC1 : C = 1
  · subst hC1; norm_num
  · have hC2 : 2 ≤ C := by omega
    have hCpos : (0 : ℚ) < (C : ℚ) := by exact_mod_cast (show 0 < C by omega)
    have hCm1 : (0 : ℚ) < ((C - 1 : ℕ) : ℚ) := by exact_mod_cast (show 0 < C - 1 by omega)
    have hbern : ∀ (m : ℕ) (x : ℚ), 0 ≤ x → 1 + (m : ℚ) * x ≤ (1 + x) ^ m := by
      intro m x hx
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, Nat.cast_succ]
        have hmx : 0 ≤ (m : ℚ) * x := mul_nonneg (Nat.cast_nonneg m) hx
        have hstep : (1 + (m : ℚ) * x) * (1 + x) ≤ (1 + x) ^ m * (1 + x) :=
          mul_le_mul_of_nonneg_right ih (by linarith)
        have hsq : 0 ≤ (m : ℚ) * x * x := mul_nonneg hmx hx
        linarith
    let x : ℚ := 1 / ((C - 1 : ℕ) : ℚ)
    have hx_nn : 0 ≤ x := div_nonneg zero_le_one (le_of_lt hCm1)
    have h1px : 1 + x = (C : ℚ) / ((C - 1 : ℕ) : ℚ) := by
      dsimp only [x]
      have hcast : ((C - 1 : ℕ) : ℚ) + 1 = (C : ℚ) := by
        have : (C - 1) + 1 = C := by omega
        exact_mod_cast this
      have hne : ((C - 1 : ℕ) : ℚ) ≠ 0 := ne_of_gt hCm1
      rw [one_add_div hne, hcast]
    have hge2 : (2 : ℚ) ≤ (1 + x) ^ C := by
      have hb := hbern C x hx_nn
      have hCx : (1 : ℚ) ≤ (C : ℚ) * x := by
        dsimp only [x]
        rw [mul_one_div, le_div_iff₀ hCm1, one_mul]
        exact_mod_cast (show C - 1 ≤ C by omega)
      linarith
    have hinv : 1 - (1 : ℚ) / (C : ℚ) = ((C - 1 : ℕ) : ℚ) / (C : ℚ) := by
      have hcast : ((C - 1 : ℕ) : ℚ) + 1 = (C : ℚ) := by
        have : (C - 1) + 1 = C := by omega
        exact_mod_cast this
      have hne : (C : ℚ) ≠ 0 := ne_of_gt hCpos
      rw [sub_div' hne, one_mul]
      congr 1; linarith
    rw [hinv]
    have hprod : (((C - 1 : ℕ) : ℚ) / (C : ℚ)) ^ C * ((C : ℚ) / ((C - 1 : ℕ) : ℚ)) ^ C = 1 := by
      rw [← mul_pow]
      have h1 : ((C - 1 : ℕ) : ℚ) / (C : ℚ) * ((C : ℚ) / ((C - 1 : ℕ) : ℚ)) = 1 := by
        have hne1 : (C : ℚ) ≠ 0 := ne_of_gt hCpos
        have hne2 : ((C - 1 : ℕ) : ℚ) ≠ 0 := ne_of_gt hCm1
        field_simp
      rw [h1, one_pow]
    have hpow_pos : (0 : ℚ) < ((C : ℚ) / ((C - 1 : ℕ) : ℚ)) ^ C :=
      pow_pos (div_pos hCpos hCm1) C
    rw [← h1px] at hprod hpow_pos
    have hnn : (0 : ℚ) ≤ (((C - 1 : ℕ) : ℚ) / (C : ℚ)) ^ C :=
      pow_nonneg (div_nonneg (le_of_lt hCm1) (le_of_lt hCpos)) C
    have h2mul : (((C - 1 : ℕ) : ℚ) / (C : ℚ)) ^ C * 2 ≤ 1 := by
      calc (((C - 1 : ℕ) : ℚ) / (C : ℚ)) ^ C * 2
          ≤ (((C - 1 : ℕ) : ℚ) / (C : ℚ)) ^ C * (1 + x) ^ C :=
            mul_le_mul_of_nonneg_left hge2 hnn
        _ = 1 := hprod
    linarith

lemma geom_half_sum_lt_one (M : ℕ) :
    ∑ r ∈ Finset.range M, ((1 : ℚ) / 2) ^ (r + 3) < 1 := by
  have hsum : ∑ r ∈ Finset.range M, ((1 : ℚ) / 2) ^ (r + 3) =
      (1 : ℚ) / 4 - ((1 : ℚ) / 2) ^ (M + 2) := by
    induction M with
    | zero => norm_num
    | succ M ih =>
      rw [Finset.sum_range_succ, ih]
      have : ((1 : ℚ) / 2) ^ (M + 1 + 2) = ((1 : ℚ) / 2) ^ (M + 2) / 2 := by
        rw [show M + 1 + 2 = (M + 2) + 1 by omega, pow_succ]; ring
      have : ((1 : ℚ) / 2) ^ (M + 3) = ((1 : ℚ) / 2) ^ (M + 2) / 2 := by
        rw [show M + 3 = (M + 2) + 1 by omega, pow_succ]; ring
      linarith
  rw [hsum]
  have hpos : (0 : ℚ) < ((1 : ℚ) / 2) ^ (M + 2) := by positivity
  linarith

lemma exists_perm_image_eq (m k : ℕ) (S1 S2 : Finset (Fin m)) (h1 : S1.card = k) (h2 : S2.card = k) :
    ∃ σ : Fin m ≃ Fin m, S1.image σ = S2 := by
  have hc1 : Fintype.card {x : Fin m // x ∈ S1} = Fintype.card {x : Fin m // x ∈ S2} := by
    simp [h1, h2]
  have hc2 : Fintype.card {x : Fin m // x ∉ S1} = Fintype.card {x : Fin m // x ∉ S2} := by
    have hS1 : (Finset.univ.filter (fun x : Fin m => x ∉ S1)).card = m - k := by
      have : Finset.univ.filter (fun x : Fin m => x ∉ S1) = Finset.univ \ S1 := by ext x; simp
      rw [this, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, h1]
    have hS2 : (Finset.univ.filter (fun x : Fin m => x ∉ S2)).card = m - k := by
      have : Finset.univ.filter (fun x : Fin m => x ∉ S2) = Finset.univ \ S2 := by ext x; simp
      rw [this, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, h2]
    simp only [Fintype.card_subtype, hS1, hS2]
  let e1 : {x : Fin m // x ∈ S1} ≃ {x : Fin m // x ∈ S2} := Fintype.equivOfCardEq hc1
  let e2 : {x : Fin m // x ∉ S1} ≃ {x : Fin m // x ∉ S2} := Fintype.equivOfCardEq hc2
  let σ : Fin m ≃ Fin m := {
    toFun := fun x => if hx : x ∈ S1 then (e1 ⟨x, hx⟩).1 else (e2 ⟨x, hx⟩).1
    invFun := fun y => if hy : y ∈ S2 then (e1.symm ⟨y, hy⟩).1 else (e2.symm ⟨y, hy⟩).1
    left_inv := fun x => by
      by_cases hx : x ∈ S1
      · simp [hx, (e1 ⟨x, hx⟩).2]
      · simp [hx, (e2 ⟨x, hx⟩).2]
    right_inv := fun y => by
      by_cases hy : y ∈ S2
      · simp [hy, (e1.symm ⟨y, hy⟩).2]
      · simp [hy, (e2.symm ⟨y, hy⟩).2]
  }
  refine ⟨σ, ?_⟩
  ext y
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩; simp only [σ, Equiv.coe_fn_mk, dif_pos hx]; exact (e1 ⟨x, hx⟩).2
  · intro hy
    refine ⟨(e1.symm ⟨y, hy⟩).1, (e1.symm ⟨y, hy⟩).2, ?_⟩
    simp only [σ, Equiv.coe_fn_mk, dif_pos (e1.symm ⟨y, hy⟩).2]
    exact congrArg Subtype.val (e1.apply_symm_apply ⟨y, hy⟩)

lemma perm_image_count (m p : ℕ) (A B0 : Finset (Fin m)) (hA : A.card = p) (hB0 : B0.card = p) :
    Nat.choose m p * (Finset.univ.filter (fun π : Equiv.Perm (Fin m) => A.image π.symm = B0)).card =
      Fintype.card (Equiv.Perm (Fin m)) := by
  let AllB : Finset (Finset (Fin m)) := (Finset.univ : Finset (Fin m)).powersetCard p
  have hAllB_card : AllB.card = Nat.choose m p := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hfiber_eq : ∀ B ∈ AllB,
      (Finset.univ.filter (fun π : Equiv.Perm (Fin m) => A.image π.symm = B)).card =
      (Finset.univ.filter (fun π : Equiv.Perm (Fin m) => A.image π.symm = B0)).card := by
    intro B hB
    have hBc : B.card = p := (Finset.mem_powersetCard.mp hB).2
    obtain ⟨σ, hσ⟩ := exists_perm_image_eq m p B B0 hBc hB0
    refine Finset.card_bij (fun π _ => σ.symm.trans π) ?_ ?_ ?_
    · intro π hπ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      have himg : A.image (σ.symm.trans π).symm = (A.image π.symm).image σ := by
        ext y; simp only [Finset.mem_image]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact ⟨π.symm x, ⟨x, hx, rfl⟩, by simp [Equiv.symm_trans_apply]⟩
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, by simp [Equiv.symm_trans_apply]⟩
      rw [himg, hπ, hσ]
    · intro π1 _ π2 _ heq
      exact Equiv.ext fun x => by
        have := congrFun (congrArg DFunLike.coe heq) (σ x)
        simpa using this
    · intro π hπ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      refine ⟨σ.trans π, ?_, by ext x; simp⟩
      have himg : A.image (σ.trans π).symm = (A.image π.symm).image σ.symm := by
        ext y; simp only [Finset.mem_image]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact ⟨π.symm x, ⟨x, hx, rfl⟩, by simp [Equiv.symm_trans_apply]⟩
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, by simp [Equiv.symm_trans_apply]⟩
      rw [himg, hπ, ← hσ]
      ext y; simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; simpa using hx
      · intro hy; exact ⟨σ y, ⟨y, hy, rfl⟩, by simp⟩
  have hpart : Fintype.card (Equiv.Perm (Fin m)) =
      ∑ B ∈ AllB, (Finset.univ.filter (fun π : Equiv.Perm (Fin m) => A.image π.symm = B)).card := by
    rw [← Finset.card_univ]
    have hmap : ∀ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))), A.image π.symm ∈ AllB := by
      intro π _
      refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_image_of_injective _ π.symm.injective, hA]
    exact Finset.card_eq_sum_card_fiberwise hmap
  rw [hpart, Finset.sum_congr rfl hfiber_eq, Finset.sum_const, hAllB_card, smul_eq_mul]

lemma div_lt_of_lt_mul_left {u a m : ℕ} (ha : 0 < a) (h : u < a * m) : u / a < m :=
  (Nat.div_lt_iff_lt_mul ha).mpr (by rw [Nat.mul_comm]; exact h)

def blockPermFun (m s r : ℕ) (h2sm : 2 * s * m ≤ 2 * r) (hs : 0 < s)
    (g : Fin m → Equiv.Perm (Fin (2 * s))) (u : Fin (2 * r)) : Fin (2 * r) :=
  if hu : u.val < 2 * s * m then
    let b := u.val / (2 * s)
    let j := u.val % (2 * s)
    have hb : b < m := div_lt_of_lt_mul_left (by omega) hu
    have hj : j < 2 * s := Nat.mod_lt _ (by omega)
    ⟨2 * s * b + (g ⟨b, hb⟩ ⟨j, hj⟩).val, by
      have h1 := (g ⟨b, hb⟩ ⟨j, hj⟩).isLt
      have h2 : 2 * s * (b + 1) ≤ 2 * s * m := Nat.mul_le_mul_left (2 * s) hb
      linarith⟩
  else u

lemma blockPermFun_inv (m s r : ℕ) (h2sm : 2 * s * m ≤ 2 * r) (hs : 0 < s)
    (g : Fin m → Equiv.Perm (Fin (2 * s))) (u : Fin (2 * r)) :
    blockPermFun m s r h2sm hs (fun ℓ => (g ℓ).symm) (blockPermFun m s r h2sm hs g u) = u := by
  apply Fin.ext
  by_cases hu : u.val < 2 * s * m
  · set b := u.val / (2 * s)
    set j := u.val % (2 * s)
    have hb : b < m := div_lt_of_lt_mul_left (by omega) hu
    have hj : j < 2 * s := Nat.mod_lt _ (by omega)
    set w := g ⟨b, hb⟩ ⟨j, hj⟩
    set v := blockPermFun m s r h2sm hs g u
    have h1 : v.val = 2 * s * b + w.val := by
      dsimp only [v]; unfold blockPermFun; rw [dif_pos hu]
    have hlt : v.val < 2 * s * m := by
      rw [h1]
      have hw := w.isLt
      have h2 : 2 * s * (b + 1) ≤ 2 * s * m := Nat.mul_le_mul_left (2 * s) hb
      linarith
    have hdiv : v.val / (2 * s) = b := by
      rw [h1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt w.isLt, add_zero]
    have hmod : v.val % (2 * s) = w.val := by
      rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt w.isLt]
    unfold blockPermFun
    rw [dif_pos hlt]
    dsimp only
    have hfb : (⟨v.val / (2 * s), div_lt_of_lt_mul_left (by omega) hlt⟩ : Fin m) = ⟨b, hb⟩ :=
      Fin.ext hdiv
    have hfw : (⟨v.val % (2 * s), Nat.mod_lt _ (by omega)⟩ : Fin (2 * s)) = w :=
      Fin.ext hmod
    rw [hfb, hfw, hdiv]
    dsimp only [w]
    rw [Equiv.symm_apply_apply]
    exact Nat.div_add_mod u.val (2 * s)
  · have h1 : blockPermFun m s r h2sm hs g u = u := by unfold blockPermFun; rw [dif_neg hu]
    rw [h1]; unfold blockPermFun; rw [dif_neg hu]

def blockPerm (m s r : ℕ) (h2sm : 2 * s * m ≤ 2 * r) (hs : 0 < s)
    (g : Fin m → Equiv.Perm (Fin (2 * s))) : Equiv.Perm (Fin (2 * r)) where
  toFun := blockPermFun m s r h2sm hs g
  invFun := blockPermFun m s r h2sm hs (fun ℓ => (g ℓ).symm)
  left_inv := blockPermFun_inv m s r h2sm hs g
  right_inv := fun u => by
    have h := blockPermFun_inv m s r h2sm hs (fun ℓ => (g ℓ).symm) u
    simpa only [Equiv.symm_symm] using h

lemma blockPerm_apply_block (m s r : ℕ) (h2sm : 2 * s * m ≤ 2 * r) (hs : 0 < s)
    (g : Fin m → Equiv.Perm (Fin (2 * s))) (ℓ : Fin m) (j : Fin (2 * s)) :
    (blockPerm m s r h2sm hs g ⟨2 * s * ℓ.val + j.val, by
      have h1 : 2 * s * (ℓ.val + 1) ≤ 2 * s * m := Nat.mul_le_mul_left (2 * s) ℓ.isLt
      have h2 := j.isLt; linarith⟩).val =
    2 * s * ℓ.val + (g ℓ j).val := by
  have hlt : 2 * s * ℓ.val + j.val < 2 * s * m := by
    have h1 : 2 * s * (ℓ.val + 1) ≤ 2 * s * m := Nat.mul_le_mul_left (2 * s) ℓ.isLt
    have h2 := j.isLt; linarith
  change (blockPermFun m s r h2sm hs g ⟨2 * s * ℓ.val + j.val, _⟩).val = _
  unfold blockPermFun
  rw [dif_pos hlt]
  dsimp only
  have hdiv : (2 * s * ℓ.val + j.val) / (2 * s) = ℓ.val := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt j.isLt, add_zero]
  have hmod : (2 * s * ℓ.val + j.val) % (2 * s) = j.val := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  have hfin_ℓ : (⟨(2 * s * ℓ.val + j.val) / (2 * s), div_lt_of_lt_mul_left (by omega) hlt⟩ : Fin m) = ℓ :=
    Fin.ext hdiv
  have hfin_j : (⟨(2 * s * ℓ.val + j.val) % (2 * s), Nat.mod_lt _ (by omega)⟩ : Fin (2 * s)) = j :=
    Fin.ext hmod
  rw [hfin_ℓ, hfin_j, hdiv]

def liftToFin (n k : ℕ) (R : Finset (Fin n)) (hR : R.card = k) (φ : Equiv.Perm (Fin k)) :
    Equiv.Perm (Fin n) where
  toFun := fun pos =>
    if hp : pos ∈ R then (R.orderIsoOfFin hR (φ ((R.orderIsoOfFin hR).symm ⟨pos, hp⟩))).1 else pos
  invFun := fun pos =>
    if hp : pos ∈ R then (R.orderIsoOfFin hR (φ.symm ((R.orderIsoOfFin hR).symm ⟨pos, hp⟩))).1 else pos
  left_inv := fun pos => by
    by_cases hp : pos ∈ R
    · simp only [dif_pos hp]
      have hmem : (R.orderIsoOfFin hR (φ ((R.orderIsoOfFin hR).symm ⟨pos, hp⟩))).1 ∈ R :=
        (R.orderIsoOfFin hR _).2
      simp only [dif_pos hmem, Subtype.coe_eta, OrderIso.symm_apply_apply, Equiv.symm_apply_apply,
        OrderIso.apply_symm_apply]
    · simp only [dif_neg hp]
  right_inv := fun pos => by
    by_cases hp : pos ∈ R
    · simp only [dif_pos hp]
      have hmem : (R.orderIsoOfFin hR (φ.symm ((R.orderIsoOfFin hR).symm ⟨pos, hp⟩))).1 ∈ R :=
        (R.orderIsoOfFin hR _).2
      simp only [dif_pos hmem, Subtype.coe_eta, OrderIso.symm_apply_apply, Equiv.apply_symm_apply,
        OrderIso.apply_symm_apply]
    · simp only [dif_neg hp]

lemma liftToFin_mem_iff (n k : ℕ) (R : Finset (Fin n)) (hR : R.card = k) (φ : Equiv.Perm (Fin k))
    (pos : Fin n) : liftToFin n k R hR φ pos ∈ R ↔ pos ∈ R := by
  dsimp only [liftToFin, Equiv.coe_fn_mk]
  by_cases hp : pos ∈ R
  · rw [dif_pos hp]; exact iff_of_true (R.orderIsoOfFin hR _).2 hp
  · rw [dif_neg hp]

lemma liftToFin_orderIso (n k : ℕ) (R : Finset (Fin n)) (hR : R.card = k) (φ : Equiv.Perm (Fin k))
    (u : Fin k) :
    liftToFin n k R hR φ (R.orderIsoOfFin hR u).1 = (R.orderIsoOfFin hR (φ u)).1 := by
  dsimp only [liftToFin, Equiv.coe_fn_mk]
  have hmem : (R.orderIsoOfFin hR u).1 ∈ R := (R.orderIsoOfFin hR u).2
  rw [dif_pos hmem]
  simp only [Subtype.coe_eta, OrderIso.symm_apply_apply]

lemma liftToFin_comp_symm (n k : ℕ) (R : Finset (Fin n)) (hR : R.card = k) (φ : Equiv.Perm (Fin k)) :
    (liftToFin n k R hR φ.symm).trans (liftToFin n k R hR φ) = Equiv.refl (Fin n) := by
  ext pos
  simp only [Equiv.trans_apply, Equiv.refl_apply]
  dsimp only [liftToFin, Equiv.coe_fn_mk]
  by_cases hp : pos ∈ R
  · rw [dif_pos hp]
    have hmem : (R.orderIsoOfFin hR (φ.symm ((R.orderIsoOfFin hR).symm ⟨pos, hp⟩))).1 ∈ R :=
      (R.orderIsoOfFin hR _).2
    rw [dif_pos hmem]
    simp only [Subtype.coe_eta, OrderIso.symm_apply_apply, Equiv.apply_symm_apply, OrderIso.apply_symm_apply]
  · rw [dif_neg hp, dif_neg hp]

lemma single_order_miss_bound (n t : ℕ) (ht : 2 ≤ t) (z : Fin n → ℤ)
    (hcube : cube3 n z) (htot : total3 n z = 0) (hr : t < positives3 n z) :
    open Classical in
    let s := t + 1
    let C := Nat.choose (2 * s) s
    let r := positives3 n z
    let m := r / s
    ((Finset.univ.filter (fun o : Equiv.Perm (Fin n) => ¬ detects3 n t o z)).card : ℚ) /
      (Fintype.card (Equiv.Perm (Fin n)) : ℚ) ≤ (1 - (1 : ℚ) / (C : ℚ)) ^ m := by
  open Classical in
  intro s C r m
  have hs_pos : 0 < s := by omega
  have hC_pos : 0 < C := Nat.choose_pos (by omega)
  let P : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => 0 < z i)
  let N : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => z i < 0)
  let Supp : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => z i ≠ 0)
  have hP_card : P.card = r := rfl
  have hval : ∀ i : Fin n, z i = (if i ∈ P then (1 : ℤ) else 0) - (if i ∈ N then (1 : ℤ) else 0) := by
    intro i; have hc := hcube i
    simp only [P, N, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;> omega
  have hN_card : N.card = r := by
    have hsum : (∑ i : Fin n, z i) = (P.card : ℤ) - (N.card : ℤ) := by
      rw [Finset.sum_congr rfl (fun i _ => hval i), Finset.sum_sub_distrib]
      have hSP : (∑ i : Fin n, if i ∈ P then (1 : ℤ) else 0) = (P.card : ℤ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; congr 1; congr 1; ext i; simp
      have hSN : (∑ i : Fin n, if i ∈ N then (1 : ℤ) else 0) = (N.card : ℤ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; congr 1; congr 1; ext i; simp
      rw [hSP, hSN]
    dsimp only [total3] at htot
    omega
  have hSupp_eq : Supp = P ∪ N := by
    ext i; simp only [Supp, P, N, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]; omega
  have hdisj_PN : Disjoint P N := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [P, N, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hSupp_card : Supp.card = 2 * r := by
    rw [hSupp_eq, Finset.card_union_of_disjoint hdisj_PN, hP_card, hN_card]; omega
  have h2sm : 2 * s * m ≤ 2 * r := by
    have : s * m ≤ r := Nat.mul_div_le r s
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 this
  let Rof : Equiv.Perm (Fin n) → Finset (Fin n) := fun o => Finset.univ.filter (fun pos : Fin n => o pos ∈ Supp)
  have hRof_card : ∀ o : Equiv.Perm (Fin n), (Rof o).card = 2 * r := by
    intro o
    have hbij : (Rof o).card = Supp.card := by
      refine Finset.card_bij (fun pos _ => o pos) ?_ ?_ ?_
      · intro pos hpos; exact (Finset.mem_filter.mp hpos).2
      · intro p1 _ p2 _ heq; exact o.injective heq
      · intro x hx; exact ⟨o.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hx⟩, Equiv.apply_symm_apply o x⟩
    rw [hbij, hSupp_card]
  let G := Fin m → Equiv.Perm (Fin (2 * s))
  let act : G → Equiv.Perm (Fin n) → Equiv.Perm (Fin n) := fun g o =>
    (liftToFin n (2 * r) (Rof o) (hRof_card o) (blockPerm m s r h2sm hs_pos g)).trans o
  have hRof_act : ∀ g o, Rof (act g o) = Rof o := by
    intro g o; ext pos
    have h := liftToFin_mem_iff n (2 * r) (Rof o) (hRof_card o) (blockPerm m s r h2sm hs_pos g) pos
    dsimp only [Rof, act] at h ⊢
    rw [Finset.mem_filter, Finset.mem_filter] at h ⊢
    simp only [Finset.mem_univ, true_and, Equiv.trans_apply] at h ⊢
    exact h
  have hact_inj : ∀ g : G, Function.Injective (act g) := by
    intro g o1 o2 heq
    have hR : Rof o1 = Rof o2 := by rw [← hRof_act g o1, heq, hRof_act g o2]
    let φ := blockPerm m s r h2sm hs_pos g
    have hτ : liftToFin n (2 * r) (Rof o1) (hRof_card o1) φ =
        liftToFin n (2 * r) (Rof o2) (hRof_card o2) φ := by
      congr 1
    have h1 : (liftToFin n (2 * r) (Rof o1) (hRof_card o1) φ).trans o1 =
        (liftToFin n (2 * r) (Rof o1) (hRof_card o1) φ).trans o2 := by
      dsimp only [act] at heq
      conv_rhs => rw [hτ]
      exact heq
    exact Equiv.ext fun pos => by
      have h2 := congrFun (congrArg DFunLike.coe h1) ((liftToFin n (2 * r) (Rof o1) (hRof_card o1) φ).symm pos)
      simpa only [Equiv.trans_apply, Equiv.apply_symm_apply] using h2
  have hact_bij : ∀ g : G, Function.Bijective (act g) := fun g =>
    Finite.injective_iff_bijective.mp (hact_inj g)
  let Miss : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter (fun o => ¬ detects3 n t o z)
  have hdouble : Fintype.card G * Miss.card =
      ∑ o : Equiv.Perm (Fin n), (Finset.univ.filter (fun g : G => ¬ detects3 n t (act g o) z)).card := by
    have h1 : ∀ g : G, (Finset.univ.filter (fun o : Equiv.Perm (Fin n) => ¬ detects3 n t (act g o) z)).card = Miss.card := by
      intro g
      refine Finset.card_bij (fun o _ => act g o) ?_ ?_ ?_
      · intro o ho; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ho).2⟩
      · intro o1 _ o2 _ heq; exact hact_inj g heq
      · intro o ho
        obtain ⟨o0, ho0⟩ := (hact_bij g).2 o
        refine ⟨o0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ho0⟩
        rw [ho0]; exact (Finset.mem_filter.mp ho).2
    have h2 : ∑ g : G, (Finset.univ.filter (fun o : Equiv.Perm (Fin n) => ¬ detects3 n t (act g o) z)).card =
        ∑ o : Equiv.Perm (Fin n), (Finset.univ.filter (fun g : G => ¬ detects3 n t (act g o) z)).card := by
      have hL : ∑ g : G, (Finset.univ.filter (fun o : Equiv.Perm (Fin n) => ¬ detects3 n t (act g o) z)).card =
          ∑ g : G, ∑ o : Equiv.Perm (Fin n), if ¬ detects3 n t (act g o) z then 1 else 0 := by
        refine Finset.sum_congr rfl fun g _ => by rw [Finset.card_filter]
      have hR : ∑ o : Equiv.Perm (Fin n), (Finset.univ.filter (fun g : G => ¬ detects3 n t (act g o) z)).card =
          ∑ o : Equiv.Perm (Fin n), ∑ g : G, if ¬ detects3 n t (act g o) z then 1 else 0 := by
        refine Finset.sum_congr rfl fun o _ => by rw [Finset.card_filter]
      rw [hL, hR, Finset.sum_comm]
    rw [← h2, Finset.sum_congr rfl (fun g _ => h1 g), Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hper_o : ∀ o : Equiv.Perm (Fin n),
      ((Finset.univ.filter (fun g : G => ¬ detects3 n t (act g o) z)).card : ℚ) ≤
        (1 - (1 : ℚ) / (C : ℚ)) ^ m * (Fintype.card G : ℚ) := by
    intro o
    let emb := (Rof o).orderIsoOfFin (hRof_card o)
    let blockIdx : Fin m → Fin (2 * s) → Fin (2 * r) := fun ℓ j =>
      ⟨2 * s * ℓ.val + j.val, by
        have h1 : 2 * s * (ℓ.val + 1) ≤ 2 * s * m := Nat.mul_le_mul_left (2 * s) ℓ.isLt
        have h2 := j.isLt; linarith⟩
    let posSet : Fin m → Finset (Fin (2 * s)) := fun ℓ =>
      Finset.univ.filter (fun j : Fin (2 * s) => z (o (emb (blockIdx ℓ j)).1) = 1)
    let BadBlock : Fin m → Finset (Equiv.Perm (Fin (2 * s))) := fun ℓ =>
      let A := posSet ℓ
      if s ≤ A.card then
        if A.card = 2 * s then ∅
        else Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * s)) =>
          A.image π.symm ≠ Finset.univ.filter (fun j : Fin (2 * s) => j.val < A.card))
      else
        if A.card = 0 then ∅
        else Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * s)) =>
          (Finset.univ \ A).image π.symm ≠ Finset.univ.filter (fun j : Fin (2 * s) => j.val < (Finset.univ \ A).card))
    have hblock_det : ∀ (g : G) (ℓ : Fin m), g ℓ ∉ BadBlock ℓ → detects3 n t (act g o) z := by
      intro g ℓ hnot
      let A := posSet ℓ
      have hseg_sum : ∀ (len : ℕ) (hlen : len < 2 * s) (sgn : ℤ),
          (∀ j : Fin (2 * s), j.val < len → z (o (emb (blockIdx ℓ (g ℓ j))).1) = sgn) →
          pref3 n (act g o) z (emb (blockIdx ℓ ⟨len, hlen⟩)).1 -
            pref3 n (act g o) z (emb (blockIdx ℓ ⟨0, by omega⟩)).1 = (len : ℤ) * sgn := by
        intro len hlen sgn hsgn
        let a := (emb (blockIdx ℓ ⟨0, by omega⟩)).1
        let b := (emb (blockIdx ℓ ⟨len, hlen⟩)).1
        have hab : a ≤ b := emb.monotone (by show 2 * s * ℓ.val + 0 ≤ 2 * s * ℓ.val + len; omega)
        rw [pref3_sub_eq n (act g o) z a b hab]
        have hsum_R : (∑ pos : Fin n, if a ≤ pos ∧ pos < b then z ((act g o) pos) else 0) =
            ∑ pos ∈ Rof o, if a ≤ pos ∧ pos < b then z ((act g o) pos) else 0 := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun pos _ hnotR => ?_
          split_ifs
          · have hnotS : (act g o) pos ∉ Supp := by
              intro hmem
              have : pos ∈ Rof (act g o) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
              rw [hRof_act] at this; exact hnotR this
            simp only [Supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnotS
            exact hnotS
          · rfl
        rw [hsum_R]
        have hsum_u : (∑ pos ∈ Rof o, if a ≤ pos ∧ pos < b then z ((act g o) pos) else 0) =
            ∑ u : Fin (2 * r), if 2 * s * ℓ.val ≤ u.val ∧ u.val < 2 * s * ℓ.val + len then
              z ((act g o) (emb u).1) else 0 := by
          refine Finset.sum_bij (fun pos hp => emb.symm ⟨pos, hp⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro p1 hp1 p2 hp2 heq
            have := congrArg (fun u => (emb u).1) heq
            simpa only [OrderIso.apply_symm_apply] using this
          · intro u _; exact ⟨(emb u).1, (emb u).2, by simp⟩
          · intro pos hp
            set u := emb.symm ⟨pos, hp⟩
            have hpos_eq : (emb u).1 = pos := by simp [u]
            rw [hpos_eq]
            have hiff : (a ≤ pos ∧ pos < b) ↔ (2 * s * ℓ.val ≤ u.val ∧ u.val < 2 * s * ℓ.val + len) := by
              rw [← hpos_eq]
              have h1 : a ≤ (emb u).1 ↔ blockIdx ℓ ⟨0, by omega⟩ ≤ u := emb.le_iff_le
              have h2 : (emb u).1 < b ↔ u < blockIdx ℓ ⟨len, hlen⟩ := emb.lt_iff_lt
              rw [h1, h2]
              constructor <;> (rintro ⟨p1, p2⟩; exact ⟨by dsimp only [blockIdx] at p1 ⊢; omega, by dsimp only [blockIdx] at p2 ⊢; omega⟩)
            by_cases hcond : a ≤ pos ∧ pos < b
            · rw [if_pos hcond, if_pos (hiff.mp hcond)]
            · rw [if_neg hcond, if_neg (fun h => hcond (hiff.mpr h))]
        rw [hsum_u]
        have hsum_range : (∑ u : Fin (2 * r), if 2 * s * ℓ.val ≤ u.val ∧ u.val < 2 * s * ℓ.val + len then
              z ((act g o) (emb u).1) else 0) = ∑ _j ∈ Finset.range len, sgn := by
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun u _ => u.val - 2 * s * ℓ.val) ?_ ?_ ?_ ?_
          · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu; rw [Finset.mem_range]; omega
          · intro u1 h1 u2 h2 heq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
            exact Fin.ext (by omega)
          · intro j hj; rw [Finset.mem_range] at hj
            refine ⟨blockIdx ℓ ⟨j, by omega⟩, ?_, by dsimp only [blockIdx]; omega⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, blockIdx]; omega
          · intro u hu
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
            let j : Fin (2 * s) := ⟨u.val - 2 * s * ℓ.val, by omega⟩
            have hu_eq : u = blockIdx ℓ j := Fin.ext (by dsimp only [blockIdx, j]; omega)
            rw [hu_eq]
            have hact_val : (act g o) (emb (blockIdx ℓ j)).1 = o (emb (blockIdx ℓ (g ℓ j))).1 := by
              dsimp only [act, Equiv.trans_apply]
              congr 1
              rw [liftToFin_orderIso]
              congr 1; congr 1
              exact Fin.ext (blockPerm_apply_block m s r h2sm hs_pos g ℓ j)
            rw [hact_val]
            exact hsgn j (by dsimp only [j]; omega)
        rw [hsum_range, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hneg_val : ∀ j : Fin (2 * s), j ∉ A → z (o (emb (blockIdx ℓ j)).1) = -1 := by
        intro j hnotA
        have hmemS : o (emb (blockIdx ℓ j)).1 ∈ Supp := (Finset.mem_filter.mp (emb (blockIdx ℓ j)).2).2
        have hne0 : z (o (emb (blockIdx ℓ j)).1) ≠ 0 := (Finset.mem_filter.mp hmemS).2
        have hc := hcube (o (emb (blockIdx ℓ j)).1)
        simp only [A, posSet, Finset.mem_filter, Finset.mem_univ, true_and] at hnotA
        omega
      dsimp only [BadBlock] at hnot
      by_cases hA_ge : s ≤ A.card
      · rw [if_pos hA_ge] at hnot
        by_cases hA_full : A.card = 2 * s
        · have hallA : ∀ j : Fin (2 * s), j ∈ A := by
            have hEq : A = Finset.univ := Finset.eq_univ_of_card A (by rw [Fintype.card_fin]; exact hA_full)
            intro j; rw [hEq]; exact Finset.mem_univ j
          have hsum := hseg_sum s (by omega) 1 (fun j _ => (Finset.mem_filter.mp (hallA (g ℓ j))).2)
          rw [detects3_iff_ordered]
          refine ⟨(emb (blockIdx ℓ ⟨0, by omega⟩)).1, (emb (blockIdx ℓ ⟨s, by omega⟩)).1,
            emb.monotone (by show 2 * s * ℓ.val + 0 ≤ 2 * s * ℓ.val + s; omega), ?_⟩
          rw [hsum, mul_one]; dsimp only [s]; omega
        · rw [if_neg hA_full] at hnot
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
          have hA_lt : A.card < 2 * s := by
            have hle : A.card ≤ 2 * s := by simpa [Fintype.card_fin] using Finset.card_le_univ A
            omega
          have hsgn : ∀ j : Fin (2 * s), j.val < A.card → z (o (emb (blockIdx ℓ (g ℓ j))).1) = 1 := by
            intro j hj
            have hj_img : j ∈ A.image (g ℓ).symm := by
              rw [hnot]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
            obtain ⟨x, hxA, hxj⟩ := Finset.mem_image.mp hj_img
            have hgj : g ℓ j = x := by rw [← hxj, Equiv.apply_symm_apply]
            rw [hgj]; exact (Finset.mem_filter.mp hxA).2
          have hsum := hseg_sum A.card hA_lt 1 hsgn
          rw [detects3_iff_ordered]
          refine ⟨(emb (blockIdx ℓ ⟨0, by omega⟩)).1, (emb (blockIdx ℓ ⟨A.card, hA_lt⟩)).1,
            emb.monotone (by show 2 * s * ℓ.val + 0 ≤ 2 * s * ℓ.val + A.card; omega), ?_⟩
          rw [hsum, mul_one]; omega
      · rw [if_neg hA_ge] at hnot
        by_cases hA_zero : A.card = 0
        · have hempA : A = ∅ := Finset.card_eq_zero.mp hA_zero
          have hsgn : ∀ j : Fin (2 * s), j.val < s → z (o (emb (blockIdx ℓ (g ℓ j))).1) = -1 := by
            intro j _; exact hneg_val (g ℓ j) (by rw [hempA]; simp)
          have hsum := hseg_sum s (by omega) (-1) hsgn
          rw [detects3_iff_ordered]
          refine ⟨(emb (blockIdx ℓ ⟨0, by omega⟩)).1, (emb (blockIdx ℓ ⟨s, by omega⟩)).1,
            emb.monotone (by show 2 * s * ℓ.val + 0 ≤ 2 * s * ℓ.val + s; omega), ?_⟩
          rw [hsum]; dsimp only [s]; omega
        · rw [if_neg hA_zero] at hnot
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
          let B := Finset.univ \ A
          have hB_card : B.card = 2 * s - A.card := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin]
          have hB_lt : B.card < 2 * s := by omega
          have hsgn : ∀ j : Fin (2 * s), j.val < B.card → z (o (emb (blockIdx ℓ (g ℓ j))).1) = -1 := by
            intro j hj
            have hj_img : j ∈ B.image (g ℓ).symm := by
              rw [hnot]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
            obtain ⟨x, hxB, hxj⟩ := Finset.mem_image.mp hj_img
            have hgj : g ℓ j = x := by rw [← hxj, Equiv.apply_symm_apply]
            rw [hgj]; exact hneg_val x (Finset.mem_sdiff.mp hxB).2
          have hsum := hseg_sum B.card hB_lt (-1) hsgn
          rw [detects3_iff_ordered]
          refine ⟨(emb (blockIdx ℓ ⟨0, by omega⟩)).1, (emb (blockIdx ℓ ⟨B.card, hB_lt⟩)).1,
            emb.monotone (by show 2 * s * ℓ.val + 0 ≤ 2 * s * ℓ.val + B.card; omega), ?_⟩
          rw [hsum]; omega
    have hBad_card : ∀ ℓ : Fin m,
        ((BadBlock ℓ).card : ℚ) ≤ (1 - (1 : ℚ) / (C : ℚ)) * (Fintype.card (Equiv.Perm (Fin (2 * s))) : ℚ) := by
      intro ℓ
      let A := posSet ℓ
      have hPerm_nn : (0 : ℚ) ≤ (Fintype.card (Equiv.Perm (Fin (2 * s))) : ℚ) := Nat.cast_nonneg _
      have h1mC_nn : (0 : ℚ) ≤ 1 - (1 : ℚ) / (C : ℚ) := by
        have h1 : (1 : ℚ) / (C : ℚ) ≤ 1 := by
          rw [div_le_one (by exact_mod_cast hC_pos)]; exact_mod_cast hC_pos
        linarith
      have hcompl_bound : ∀ (X : Finset (Fin (2 * s))),
          let B0 := Finset.univ.filter (fun j : Fin (2 * s) => j.val < X.card)
          ((Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * s)) => X.image π.symm ≠ B0)).card : ℚ) ≤
            (1 - (1 : ℚ) / (C : ℚ)) * (Fintype.card (Equiv.Perm (Fin (2 * s))) : ℚ) := by
        intro X B0
        have hX_le : X.card ≤ 2 * s := by simpa [Fintype.card_fin] using Finset.card_le_univ X
        have hB0_card : B0.card = X.card := by
          have hbij : B0.card = (Finset.range X.card).card := by
            refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
            · intro j hj; simp only [B0, Finset.mem_filter, Finset.mem_univ, true_and] at hj; exact Finset.mem_range.mpr hj
            · intro j1 _ j2 _ heq; exact Fin.ext heq
            · intro k hk; rw [Finset.mem_range] at hk
              exact ⟨⟨k, by omega⟩, by simp only [B0, Finset.mem_filter, Finset.mem_univ, true_and]; exact hk, rfl⟩
          rw [hbij, Finset.card_range]
        have hcnt := perm_image_count (2 * s) X.card X B0 rfl hB0_card
        have hsplit : (Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * s)) => X.image π.symm ≠ B0)).card +
            (Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * s)) => X.image π.symm = B0)).card =
            Fintype.card (Equiv.Perm (Fin (2 * s))) := by
          have hdj : Disjoint (Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * s)) => X.image π.symm ≠ B0))
              (Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * s)) => X.image π.symm = B0)) := by
            rw [Finset.disjoint_left]; intro π h1 h2
            exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
          rw [← Finset.card_union_of_disjoint hdj]
          have hun : Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * s)) => X.image π.symm ≠ B0) ∪
              Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * s)) => X.image π.symm = B0) = Finset.univ := by
            ext π; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact ne_or_eq _ _
          rw [hun, Finset.card_univ]
        have hchoose_le : Nat.choose (2 * s) X.card ≤ C := choose_le_central s X.card hX_le
        have hgood_lb : (Fintype.card (Equiv.Perm (Fin (2 * s))) : ℚ) / (C : ℚ) ≤
            ((Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * s)) => X.image π.symm = B0)).card : ℚ) := by
          rw [div_le_iff₀ (by exact_mod_cast hC_pos)]
          have hnat : Fintype.card (Equiv.Perm (Fin (2 * s))) ≤
              (Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * s)) => X.image π.symm = B0)).card * C := by
            rw [← hcnt, Nat.mul_comm]
            exact Nat.mul_le_mul_left _ hchoose_le
          exact_mod_cast hnat
        have hsplit_q : ((Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * s)) => X.image π.symm ≠ B0)).card : ℚ) +
            ((Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * s)) => X.image π.symm = B0)).card : ℚ) =
            (Fintype.card (Equiv.Perm (Fin (2 * s))) : ℚ) := by exact_mod_cast hsplit
        linarith [show (1 - (1 : ℚ) / (C : ℚ)) * (Fintype.card (Equiv.Perm (Fin (2 * s))) : ℚ) =
          (Fintype.card (Equiv.Perm (Fin (2 * s))) : ℚ) - (Fintype.card (Equiv.Perm (Fin (2 * s))) : ℚ) / (C : ℚ) by ring]
      dsimp only [BadBlock]
      split_ifs
      · simp only [Finset.card_empty, Nat.cast_zero]; exact mul_nonneg h1mC_nn hPerm_nn
      · exact hcompl_bound A
      · simp only [Finset.card_empty, Nat.cast_zero]; exact mul_nonneg h1mC_nn hPerm_nn
      · exact hcompl_bound (Finset.univ \ A)
    have hsub_pi : Finset.univ.filter (fun g : G => ¬ detects3 n t (act g o) z) ⊆ Fintype.piFinset BadBlock := by
      intro g hg
      have hndet : ¬ detects3 n t (act g o) z := (Finset.mem_filter.mp hg).2
      rw [Fintype.mem_piFinset]
      intro ℓ
      by_contra hnot
      exact hndet (hblock_det g ℓ hnot)
    have hcard_le : (Finset.univ.filter (fun g : G => ¬ detects3 n t (act g o) z)).card ≤
        ∏ ℓ : Fin m, (BadBlock ℓ).card := by
      rw [← Fintype.card_piFinset]
      exact Finset.card_le_card hsub_pi
    have hcard_q : ((Finset.univ.filter (fun g : G => ¬ detects3 n t (act g o) z)).card : ℚ) ≤
        ∏ ℓ : Fin m, ((BadBlock ℓ).card : ℚ) := by
      exact_mod_cast hcard_le
    have hprod_le : ∏ ℓ : Fin m, ((BadBlock ℓ).card : ℚ) ≤
        ∏ _ℓ : Fin m, ((1 - (1 : ℚ) / (C : ℚ)) * (Fintype.card (Equiv.Perm (Fin (2 * s))) : ℚ)) := by
      have hgen : ∀ S : Finset (Fin m), ∏ ℓ ∈ S, ((BadBlock ℓ).card : ℚ) ≤
          ∏ _ℓ ∈ S, ((1 - (1 : ℚ) / (C : ℚ)) * (Fintype.card (Equiv.Perm (Fin (2 * s))) : ℚ)) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | @insert a S ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          have hnn : 0 ≤ ∏ ℓ ∈ S, ((BadBlock ℓ).card : ℚ) :=
            Finset.prod_nonneg fun ℓ _ => Nat.cast_nonneg _
          have ha_nn : 0 ≤ (1 - (1 : ℚ) / (C : ℚ)) * (Fintype.card (Equiv.Perm (Fin (2 * s))) : ℚ) :=
            le_trans (Nat.cast_nonneg _) (hBad_card a)
          exact mul_le_mul (hBad_card a) ih hnn ha_nn
      exact hgen Finset.univ
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow] at hprod_le
    have hG_card : (Fintype.card (Equiv.Perm (Fin (2 * s))) : ℚ) ^ m = (Fintype.card G : ℚ) := by
      dsimp only [G]; rw [Fintype.card_fun, Fintype.card_fin]; push_cast; rfl
    rw [hG_card] at hprod_le
    exact le_trans hcard_q hprod_le
  have hsum_le : (Fintype.card G : ℚ) * (Miss.card : ℚ) ≤
      (Fintype.card (Equiv.Perm (Fin n)) : ℚ) * ((1 - (1 : ℚ) / (C : ℚ)) ^ m * (Fintype.card G : ℚ)) := by
    have hdq : (Fintype.card G : ℚ) * (Miss.card : ℚ) =
        ∑ o : Equiv.Perm (Fin n), ((Finset.univ.filter (fun g : G => ¬ detects3 n t (act g o) z)).card : ℚ) := by
      exact_mod_cast hdouble
    rw [hdq]
    calc ∑ o : Equiv.Perm (Fin n), ((Finset.univ.filter (fun g : G => ¬ detects3 n t (act g o) z)).card : ℚ)
        ≤ ∑ _o : Equiv.Perm (Fin n), ((1 - (1 : ℚ) / (C : ℚ)) ^ m * (Fintype.card G : ℚ)) :=
          Finset.sum_le_sum fun o _ => hper_o o
      _ = (Fintype.card (Equiv.Perm (Fin n)) : ℚ) * ((1 - (1 : ℚ) / (C : ℚ)) ^ m * (Fintype.card G : ℚ)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hG_pos : (0 : ℚ) < (Fintype.card G : ℚ) := by exact_mod_cast Fintype.card_pos (α := G)
  have hP_pos : (0 : ℚ) < (Fintype.card (Equiv.Perm (Fin n)) : ℚ) := by
    exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin n))
  rw [div_le_iff₀ hP_pos]
  nlinarith

lemma part4_prob_bound (n t f d : ℕ) (ht : 2 ≤ t) (h2s : 2 * (t + 1) ≤ n) (hnd : n ≤ 2 ^ d) :
    covers3 n t f (8 * (t + 1) * Nat.choose (2 * (t + 1)) (t + 1) * (2 * f + 2 * d + 1)) := by
  open Classical in
  let s := t + 1
  let C := Nat.choose (2 * s) s
  let B := 8 * s * C
  let K := 2 * f + 2 * d + 1
  let L := f + 2 * d + 1
  have hC_pos : 1 ≤ C := Nat.choose_pos (by omega)
  have hB_pos : 0 < B := by
    have : 1 ≤ s := by omega
    have : 0 < 8 * s := by omega
    exact Nat.mul_pos this hC_pos
  have hK_pos : 0 < K := by omega
  have hLK : L ≤ K := by omega
  let Batch := Fin B → Equiv.Perm (Fin n)
  let Space := Fin K → Batch
  let wordDetects : Space → (Fin n → ℤ) → Prop := fun M z =>
    f < (Finset.univ.filter (fun p : Fin K × Fin B => detects3 n t (M p.1 p.2) z)).card
  let AllBadZ : Finset (Fin n → ℤ) :=
    ((Finset.univ : Finset (Fin n)).powerset ×ˢ (Finset.univ : Finset (Fin n)).powerset).image
      (fun p => fun i : Fin n => if i ∈ p.1 then (1 : ℤ) else if i ∈ p.2 then -1 else 0) |>.filter
      (fun z => cube3 n z ∧ total3 n z = 0 ∧ t < positives3 n z)
  have hAllBadZ_mem : ∀ z : Fin n → ℤ, cube3 n z → total3 n z = 0 → t < positives3 n z → z ∈ AllBadZ := by
    intro z hc htot hpos
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(Finset.univ.filter (fun i => z i = 1),
      Finset.univ.filter (fun i => z i = -1)), Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
        Finset.mem_powerset.mpr (Finset.subset_univ _)⟩, funext fun i => ?_⟩, hc, htot, hpos⟩
    have hi := hc i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;> omega
  have hword_miss : ∀ z ∈ AllBadZ,
      ((Finset.univ.filter (fun M : Space => ¬ wordDetects M z)).card : ℚ) / (Fintype.card Space : ℚ) ≤
        ((2 : ℚ) ^ K) * ((1 : ℚ) / 2) ^ (4 * positives3 n z * L) := by
    intro z hz
    obtain ⟨_, hcube, htot, hpos⟩ := Finset.mem_filter.mp hz
    let r := positives3 n z
    let m := r / s
    have hm_bound : 4 * r ≤ 8 * s * m := by
      have hdiv : r < (m + 1) * s := by
        have := Nat.lt_div_mul_add (a := r) (b := s) (by omega)
        dsimp only [m]; linarith
      have hm_ge1 : 1 ≤ m := Nat.div_pos (by omega) (by omega)
      nlinarith
    have hsingle := single_order_miss_bound n t ht z hcube htot hpos
    let Miss1 : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter (fun o => ¬ detects3 n t o z)
    let MissB : Finset Batch := Fintype.piFinset (fun _ : Fin B => Miss1)
    have hMissB_frac : (MissB.card : ℚ) / (Fintype.card Batch : ℚ) ≤ ((1 : ℚ) / 2) ^ (4 * r) := by
      have hBc : (MissB.card : ℚ) = (Miss1.card : ℚ) ^ B := by
        rw [Fintype.card_piFinset_const, Nat.cast_pow]
      have hTotB : (Fintype.card Batch : ℚ) = (Fintype.card (Equiv.Perm (Fin n)) : ℚ) ^ B := by
        dsimp only [Batch]; rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
      rw [hBc, hTotB, ← div_pow]
      have hnn : 0 ≤ (Miss1.card : ℚ) / (Fintype.card (Equiv.Perm (Fin n)) : ℚ) :=
        div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hpow1 : ((Miss1.card : ℚ) / (Fintype.card (Equiv.Perm (Fin n)) : ℚ)) ^ B ≤
          ((1 - (1 : ℚ) / (C : ℚ)) ^ m) ^ B := pow_le_pow_left₀ hnn hsingle B
      have hpow2 : ((1 - (1 : ℚ) / (C : ℚ)) ^ m) ^ B =
          ((1 - (1 : ℚ) / (C : ℚ)) ^ C) ^ (8 * s * m) := by
        rw [← pow_mul, ← pow_mul]; congr 1; dsimp only [B]; ring
      have h1mC_nn : 0 ≤ (1 - (1 : ℚ) / (C : ℚ)) ^ C := by
        refine pow_nonneg ?_ C
        have : (1 : ℚ) / (C : ℚ) ≤ 1 := by rw [div_le_one (by exact_mod_cast hC_pos)]; exact_mod_cast hC_pos
        linarith
      have hpow3 : ((1 - (1 : ℚ) / (C : ℚ)) ^ C) ^ (8 * s * m) ≤ ((1 : ℚ) / 2) ^ (8 * s * m) :=
        pow_le_pow_left₀ h1mC_nn (one_sub_inv_pow_le_half C hC_pos) (8 * s * m)
      have hpow4 : ((1 : ℚ) / 2) ^ (8 * s * m) ≤ ((1 : ℚ) / 2) ^ (4 * r) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hm_bound
      exact le_trans hpow1 (by rw [hpow2]; exact le_trans hpow3 hpow4)
    let FailS : Finset (Fin K) → Finset Space := fun S =>
      Fintype.piFinset (fun k : Fin K => if k ∈ S then MissB else Finset.univ)
    have hsub_union : Finset.univ.filter (fun M : Space => ¬ wordDetects M z) ⊆
        ((Finset.univ : Finset (Fin K)).powersetCard L).biUnion FailS := by
      intro M hM
      have hnotw : ¬ wordDetects M z := (Finset.mem_filter.mp hM).2
      dsimp only [wordDetects] at hnotw
      let GoodK : Finset (Fin K) := Finset.univ.filter (fun k : Fin K => ∃ i : Fin B, detects3 n t (M k i) z)
      have hGoodK_le : GoodK.card ≤ f := by
        have hle_pairs : GoodK.card ≤ (Finset.univ.filter (fun p : Fin K × Fin B => detects3 n t (M p.1 p.2) z)).card := by
          have hsub : GoodK ⊆ (Finset.univ.filter (fun p : Fin K × Fin B => detects3 n t (M p.1 p.2) z)).image Prod.fst := by
            intro k hk
            obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hk).2
            exact Finset.mem_image.mpr ⟨(k, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
          exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
        omega
      let BadK : Finset (Fin K) := Finset.univ \ GoodK
      have hBadK_ge : L ≤ BadK.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        dsimp only [K, L]; omega
      obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hBadK_ge
      refine Finset.mem_biUnion.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩, ?_⟩
      rw [Fintype.mem_piFinset]
      intro k
      by_cases hkS : k ∈ S
      · rw [if_pos hkS, Fintype.mem_piFinset]
        intro i
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        intro hdet
        have hkBad := hSsub hkS
        have hnotG := (Finset.mem_sdiff.mp hkBad).2
        exact hnotG (Finset.mem_filter.mpr ⟨Finset.mem_univ k, i, hdet⟩)
      · rw [if_neg hkS]; exact Finset.mem_univ _
    have hFailS_frac : ∀ S ∈ (Finset.univ : Finset (Fin K)).powersetCard L,
        ((FailS S).card : ℚ) / (Fintype.card Space : ℚ) ≤ ((1 : ℚ) / 2) ^ (4 * r * L) := by
      intro S hS
      have hSc : S.card = L := (Finset.mem_powersetCard.mp hS).2
      have hSpace_card : (Fintype.card Space : ℚ) = (Fintype.card Batch : ℚ) ^ K := by
        dsimp only [Space]; rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
      have hFail_card : ((FailS S).card : ℚ) = (MissB.card : ℚ) ^ L * (Fintype.card Batch : ℚ) ^ (K - L) := by
        dsimp only [FailS]
        rw [Fintype.card_piFinset]
        have hprod : ∏ k : Fin K, (if k ∈ S then MissB else (Finset.univ : Finset Batch)).card =
            (∏ _k ∈ S, MissB.card) * (∏ _k ∈ Finset.univ \ S, Fintype.card Batch) := by
          have hun : S ∪ (Finset.univ \ S) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ S)
          conv_lhs => rw [← hun]
          rw [Finset.prod_union Finset.disjoint_sdiff]
          congr 1
          · refine Finset.prod_congr rfl fun k hk => by rw [if_pos hk]
          · refine Finset.prod_congr rfl fun k hk => by rw [if_neg (Finset.mem_sdiff.mp hk).2, Finset.card_univ]
        rw [hprod, Finset.prod_const, Finset.prod_const, hSc,
            Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin, hSc]
        push_cast; rfl
      have hBatch_pos : (0 : ℚ) < (Fintype.card Batch : ℚ) := by
        exact_mod_cast Fintype.card_pos (α := Batch)
      rw [hFail_card, hSpace_card]
      have hK_split : (Fintype.card Batch : ℚ) ^ K = (Fintype.card Batch : ℚ) ^ L * (Fintype.card Batch : ℚ) ^ (K - L) := by
        rw [← pow_add, show L + (K - L) = K by omega]
      rw [hK_split, mul_div_mul_right _ _ (ne_of_gt (pow_pos hBatch_pos _)), ← div_pow]
      have hnn : 0 ≤ (MissB.card : ℚ) / (Fintype.card Batch : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      calc ((MissB.card : ℚ) / (Fintype.card Batch : ℚ)) ^ L
          ≤ (((1 : ℚ) / 2) ^ (4 * r)) ^ L := pow_le_pow_left₀ hnn hMissB_frac L
        _ = ((1 : ℚ) / 2) ^ (4 * r * L) := by rw [← pow_mul]
    have hSp_pos : (0 : ℚ) < (Fintype.card Space : ℚ) := by exact_mod_cast Fintype.card_pos (α := Space)
    have hcard_le : (Finset.univ.filter (fun M : Space => ¬ wordDetects M z)).card ≤
        ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard L, (FailS S).card :=
      le_trans (Finset.card_le_card hsub_union) Finset.card_biUnion_le
    calc ((Finset.univ.filter (fun M : Space => ¬ wordDetects M z)).card : ℚ) / (Fintype.card Space : ℚ)
        ≤ (∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard L, ((FailS S).card : ℚ)) / (Fintype.card Space : ℚ) := by
          apply div_le_div_of_nonneg_right _ (le_of_lt hSp_pos); exact_mod_cast hcard_le
      _ = ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard L, ((FailS S).card : ℚ) / (Fintype.card Space : ℚ) := by
          rw [div_eq_mul_inv, Finset.sum_mul]
          refine Finset.sum_congr rfl fun _ _ => (div_eq_mul_inv _ _).symm
      _ ≤ ∑ _S ∈ (Finset.univ : Finset (Fin K)).powersetCard L, ((1 : ℚ) / 2) ^ (4 * r * L) :=
          Finset.sum_le_sum hFailS_frac
      _ = ((Nat.choose K L : ℕ) : ℚ) * ((1 : ℚ) / 2) ^ (4 * r * L) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ((2 : ℚ) ^ K) * ((1 : ℚ) / 2) ^ (4 * r * L) := by
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by norm_num) _)
          exact_mod_cast choose_le_two_pow K L
  have hlayer_card : ∀ r : ℕ, (AllBadZ.filter (fun z => positives3 n z = r)).card ≤ n ^ (2 * r) := by
    intro r
    let PairR := (Finset.univ : Finset (Fin n)).powersetCard r ×ˢ (Finset.univ : Finset (Fin n)).powersetCard r
    let mkZ : Finset (Fin n) × Finset (Fin n) → (Fin n → ℤ) := fun p i =>
      if i ∈ p.1 then 1 else if i ∈ p.2 then -1 else 0
    have hsub : AllBadZ.filter (fun z => positives3 n z = r) ⊆ PairR.image mkZ := by
      intro z hz
      obtain ⟨hzA, hpos⟩ := Finset.mem_filter.mp hz
      obtain ⟨_, hcube, htot, _⟩ := Finset.mem_filter.mp hzA
      let P := Finset.univ.filter (fun i : Fin n => z i = 1)
      let N := Finset.univ.filter (fun i : Fin n => z i = -1)
      have hP_eq : P = Finset.univ.filter (fun i : Fin n => 0 < z i) := by
        ext i; simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]; have := hcube i; omega
      have hPc : P.card = r := by rw [hP_eq]; exact hpos
      have hNc : N.card = r := by
        have hval : ∀ i : Fin n, z i = (if i ∈ P then (1 : ℤ) else 0) - (if i ∈ N then (1 : ℤ) else 0) := by
          intro i; have := hcube i; simp only [P, N, Finset.mem_filter, Finset.mem_univ, true_and]; split_ifs <;> omega
        have hsum : (∑ i : Fin n, z i) = (P.card : ℤ) - (N.card : ℤ) := by
          rw [Finset.sum_congr rfl (fun i _ => hval i), Finset.sum_sub_distrib]
          have hSP : (∑ i : Fin n, if i ∈ P then (1 : ℤ) else 0) = (P.card : ℤ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; congr 1; congr 1; ext i; simp
          have hSN : (∑ i : Fin n, if i ∈ N then (1 : ℤ) else 0) = (N.card : ℤ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; congr 1; congr 1; ext i; simp
          rw [hSP, hSN]
        dsimp only [total3] at htot; omega
      refine Finset.mem_image.mpr ⟨(P, N), Finset.mem_product.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hPc⟩,
         Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hNc⟩⟩, funext fun i => ?_⟩
      dsimp only [mkZ]; have := hcube i; simp only [P, N, Finset.mem_filter, Finset.mem_univ, true_and]; split_ifs <;> omega
    calc (AllBadZ.filter (fun z => positives3 n z = r)).card
        ≤ (PairR.image mkZ).card := Finset.card_le_card hsub
      _ ≤ PairR.card := Finset.card_image_le
      _ = Nat.choose n r * Nat.choose n r := by
          dsimp only [PairR]
          rw [Finset.card_product, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      _ ≤ n ^ r * n ^ r := Nat.mul_le_mul (choose_le_pow n r) (choose_le_pow n r)
      _ = n ^ (2 * r) := by rw [← pow_add, show r + r = 2 * r by omega]
  have htotal_miss :
      ((AllBadZ.biUnion (fun z => Finset.univ.filter (fun M : Space => ¬ wordDetects M z))).card : ℚ) /
        (Fintype.card Space : ℚ) < 1 := by
    have hSp_pos : (0 : ℚ) < (Fintype.card Space : ℚ) := by exact_mod_cast Fintype.card_pos (α := Space)
    have h1 : ((AllBadZ.biUnion (fun z => Finset.univ.filter (fun M : Space => ¬ wordDetects M z))).card : ℚ) /
        (Fintype.card Space : ℚ) ≤
        ∑ z ∈ AllBadZ, ((Finset.univ.filter (fun M : Space => ¬ wordDetects M z)).card : ℚ) / (Fintype.card Space : ℚ) := by
      have hsd : ∑ z ∈ AllBadZ, ((Finset.univ.filter (fun M : Space => ¬ wordDetects M z)).card : ℚ) / (Fintype.card Space : ℚ) =
          (∑ z ∈ AllBadZ, ((Finset.univ.filter (fun M : Space => ¬ wordDetects M z)).card : ℚ)) / (Fintype.card Space : ℚ) := by
        rw [div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun _ _ => (div_eq_mul_inv _ _).symm
      rw [hsd]
      apply div_le_div_of_nonneg_right _ (le_of_lt hSp_pos)
      exact_mod_cast Finset.card_biUnion_le
    have h2 : ∑ z ∈ AllBadZ, ((Finset.univ.filter (fun M : Space => ¬ wordDetects M z)).card : ℚ) / (Fintype.card Space : ℚ) ≤
        ∑ z ∈ AllBadZ, ((2 : ℚ) ^ K) * ((1 : ℚ) / 2) ^ (4 * positives3 n z * L) :=
      Finset.sum_le_sum hword_miss
    have hpart : ∑ z ∈ AllBadZ, ((2 : ℚ) ^ K) * ((1 : ℚ) / 2) ^ (4 * positives3 n z * L) =
        ∑ r ∈ Finset.Icc s n, ∑ _z ∈ AllBadZ.filter (fun z => positives3 n z = r),
          ((2 : ℚ) ^ K) * ((1 : ℚ) / 2) ^ (4 * r * L) := by
      have hmaps : ∀ z ∈ AllBadZ, positives3 n z ∈ Finset.Icc s n := by
        intro z hz
        obtain ⟨_, _, _, hpos⟩ := Finset.mem_filter.mp hz
        have hle : positives3 n z ≤ n := by
          dsimp only [positives3]; simpa [Fintype.card_fin] using Finset.card_filter_le (Finset.univ : Finset (Fin n)) _
        exact Finset.mem_Icc.mpr ⟨by omega, hle⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun z hz => ?_
      rw [(Finset.mem_filter.mp hz).2]
    have hlayer_bound : ∀ r ∈ Finset.Icc s n,
        ∑ _z ∈ AllBadZ.filter (fun z => positives3 n z = r), ((2 : ℚ) ^ K) * ((1 : ℚ) / 2) ^ (4 * r * L) ≤
          ((1 : ℚ) / 2) ^ r := by
      intro r hr
      rw [Finset.mem_Icc] at hr
      rw [Finset.sum_const, nsmul_eq_mul]
      have hr3 : 3 ≤ r := by omega
      have hcard_q : ((AllBadZ.filter (fun z => positives3 n z = r)).card : ℚ) ≤ (2 : ℚ) ^ (2 * d * r) := by
        have hnat : (AllBadZ.filter (fun z => positives3 n z = r)).card ≤ 2 ^ (2 * d * r) := by
          calc (AllBadZ.filter (fun z => positives3 n z = r)).card
              ≤ n ^ (2 * r) := hlayer_card r
            _ ≤ (2 ^ d) ^ (2 * r) := Nat.pow_le_pow_left hnd (2 * r)
            _ = 2 ^ (2 * d * r) := by rw [← pow_mul, show d * (2 * r) = 2 * d * r by ring]
        exact_mod_cast hnat
      have hexp : 2 * d * r + K + r ≤ 4 * r * L := by
        dsimp only [K, L]
        nlinarith
      calc ((AllBadZ.filter (fun z => positives3 n z = r)).card : ℚ) * (((2 : ℚ) ^ K) * ((1 : ℚ) / 2) ^ (4 * r * L))
          ≤ (2 : ℚ) ^ (2 * d * r) * (((2 : ℚ) ^ K) * ((1 : ℚ) / 2) ^ (4 * r * L)) := by
            apply mul_le_mul_of_nonneg_right hcard_q (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (by norm_num) _))
        _ = (2 : ℚ) ^ (2 * d * r + K) * ((1 : ℚ) / 2) ^ (4 * r * L) := by
            rw [← mul_assoc, ← pow_add]
        _ ≤ (2 : ℚ) ^ (2 * d * r + K) * ((1 : ℚ) / 2) ^ (2 * d * r + K + r) := by
            apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by norm_num) _)
            exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp
        _ = ((1 : ℚ) / 2) ^ r := by
            rw [pow_add ((1 : ℚ) / 2) (2 * d * r + K) r, ← mul_assoc, ← mul_pow]; norm_num
    have hsum_Icc : ∑ r ∈ Finset.Icc s n, ((1 : ℚ) / 2) ^ r < 1 := by
      have hsub : Finset.Icc s n ⊆ (Finset.range (n + 1)).image (fun k => k + 3) := by
        intro r hr
        rw [Finset.mem_Icc] at hr
        exact Finset.mem_image.mpr ⟨r - 3, Finset.mem_range.mpr (by omega), by omega⟩
      have hle1 : ∑ r ∈ Finset.Icc s n, ((1 : ℚ) / 2) ^ r ≤
          ∑ r ∈ (Finset.range (n + 1)).image (fun k => k + 3), ((1 : ℚ) / 2) ^ r :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => pow_nonneg (by norm_num) _)
      rw [Finset.sum_image (fun a _ b _ h => by omega)] at hle1
      exact lt_of_le_of_lt hle1 (geom_half_sum_lt_one (n + 1))
    calc ((AllBadZ.biUnion (fun z => Finset.univ.filter (fun M : Space => ¬ wordDetects M z))).card : ℚ) /
            (Fintype.card Space : ℚ)
        ≤ ∑ r ∈ Finset.Icc s n, ∑ _z ∈ AllBadZ.filter (fun z => positives3 n z = r),
            ((2 : ℚ) ^ K) * ((1 : ℚ) / 2) ^ (4 * r * L) := by
          rw [← hpart]; exact le_trans h1 h2
      _ ≤ ∑ r ∈ Finset.Icc s n, ((1 : ℚ) / 2) ^ r := Finset.sum_le_sum hlayer_bound
      _ < 1 := hsum_Icc
  have hcard_lt : (AllBadZ.biUnion (fun z => Finset.univ.filter (fun M : Space => ¬ wordDetects M z))).card <
      Fintype.card Space := by
    have hSp_pos : (0 : ℚ) < (Fintype.card Space : ℚ) := by exact_mod_cast Fintype.card_pos (α := Space)
    have hq : ((AllBadZ.biUnion (fun z => Finset.univ.filter (fun M : Space => ¬ wordDetects M z))).card : ℚ) <
        (Fintype.card Space : ℚ) := (div_lt_one hSp_pos).mp htotal_miss
    exact_mod_cast hq
  have hne : (Finset.univ \ AllBadZ.biUnion (fun z => Finset.univ.filter (fun M : Space => ¬ wordDetects M z))).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset Space) ⊆
        AllBadZ.biUnion (fun z => Finset.univ.filter (fun M : Space => ¬ wordDetects M z)) :=
      Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ] at hle
    omega
  obtain ⟨M, hM⟩ := hne
  have hM_good : ∀ z ∈ AllBadZ, wordDetects M z := by
    intro z hz
    have hnot := (Finset.mem_sdiff.mp hM).2
    by_contra hbad
    exact hnot (Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_filter.mpr ⟨Finset.mem_univ M, hbad⟩⟩)
  let e : Fin (B * K) ≃ Fin K × Fin B :=
    (Equiv.cast (congrArg Fin (Nat.mul_comm B K))).trans finProdFinEquiv.symm
  refine ⟨fun j => M (e j).1 (e j).2, fun z hcube htot hpos => ?_⟩
  have hwd := hM_good z (hAllBadZ_mem z hcube htot hpos)
  dsimp only [wordDetects] at hwd
  have hcard_eq : (Finset.univ.filter (fun j : Fin (B * K) => detects3 n t (M (e j).1 (e j).2) z)).card =
      (Finset.univ.filter (fun p : Fin K × Fin B => detects3 n t (M p.1 p.2) z)).card := by
    refine Finset.card_bij (fun j _ => e j) ?_ ?_ ?_
    · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
    · intro j1 _ j2 _ heq; exact e.injective heq
    · intro p hp
      refine ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Equiv.apply_symm_apply e p⟩
      simpa only [Equiv.apply_symm_apply] using (Finset.mem_filter.mp hp).2
  simpa only [B, K, s, C, hcard_eq] using hwd

lemma ite_dec_eq {α : Type*} (P : Prop) (d1 d2 : Decidable P) (a b : α) :
    @ite α P d1 a b = @ite α P d2 a b := by
  rw [Subsingleton.elim d1 d2]

end PEqualNP.Outside.L_lib_2437_aux

theorem PEqualNP.Outside.L_lib_2437 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n t f : ℕ, 2 ≤ t → 2*(t+1) ≤ n →
  let I := Fin n
  let W := I → ℤ
  let cube := fun (z : W) => ∀ i, (z i).natAbs ≤ 1
  let total := fun (z : W) => ∑ i, z i
  let positives := fun (z : W) => (Finset.univ.filter (fun i => 0 < z i)).card
  let pref := fun (o : I ≃ I) (z : W) (a : I) => ∑ i : I, if i < a then z (o i) else 0
  let detects := fun (o : I ≃ I) (z : W) =>
    ∃ a b : I, t < (pref o z a - pref o z b).natAbs
  let covers := fun (q : ℕ) => ∃ orders : Fin q → (I ≃ I), ∀ z : W,
    cube z → total z = 0 → t < positives z →
    f < (Finset.univ.filter (fun j => detects (orders j) z)).card
  let s := t+1
  let C := Nat.choose (2*s) s
  (∀ q, covers q → f < q ∧ n ≤ 2+3*2^(q-f) ∧ (f+1)*C ≤ 2*s*q) ∧
    ∀ d : ℕ, n ≤ 2^d → covers (8*s*C*(2*f+2*d+1))) := by
  intro n t f ht h2s I W cube total positives pref detects covers s C
  have hpos_eq : positives = PEqualNP.Outside.L_lib_2437_aux.positives3 n := by
    funext z
    dsimp only [positives, PEqualNP.Outside.L_lib_2437_aux.positives3]
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hpref_eq : pref = PEqualNP.Outside.L_lib_2437_aux.pref3 n := by
    funext o z a
    dsimp only [pref, PEqualNP.Outside.L_lib_2437_aux.pref3]
    refine Finset.sum_congr rfl fun i _ => PEqualNP.Outside.L_lib_2437_aux.ite_dec_eq _ _ _ _ _
  have hdet_eq : detects = PEqualNP.Outside.L_lib_2437_aux.detects3 n t := by
    funext o z
    dsimp only [detects, PEqualNP.Outside.L_lib_2437_aux.detects3]
    rw [hpref_eq]
  have hcov_eq : covers = PEqualNP.Outside.L_lib_2437_aux.covers3 n t f := by
    funext q
    dsimp only [covers, PEqualNP.Outside.L_lib_2437_aux.covers3, cube, total]
    rw [hpos_eq, hdet_eq]
    apply propext
    constructor
    · rintro ⟨orders, hord⟩
      refine ⟨orders, fun z hc ht0 hp => ?_⟩
      have h1 := hord z hc ht0 hp
      have heq : (@Finset.filter (Fin q) (fun j => PEqualNP.Outside.L_lib_2437_aux.detects3 n t (orders j) z)
          (fun j => Classical.propDecidable _) Finset.univ).card =
          (@Finset.filter (Fin q) (fun j => PEqualNP.Outside.L_lib_2437_aux.detects3 n t (orders j) z)
          (Classical.decPred _) Finset.univ).card := by
        congr 1
      rwa [← heq]
    · rintro ⟨orders, hord⟩
      refine ⟨orders, fun z hc ht0 hp => ?_⟩
      have h1 := hord z hc ht0 hp
      have heq : (@Finset.filter (Fin q) (fun j => PEqualNP.Outside.L_lib_2437_aux.detects3 n t (orders j) z)
          (fun j => Classical.propDecidable _) Finset.univ).card =
          (@Finset.filter (Fin q) (fun j => PEqualNP.Outside.L_lib_2437_aux.detects3 n t (orders j) z)
          (Classical.decPred _) Finset.univ).card := by
        congr 1
      rwa [heq]
  rw [hcov_eq]
  refine ⟨fun q hcov => ⟨?_, ?_, ?_⟩, fun d hnd => ?_⟩
  · exact PEqualNP.Outside.L_lib_2437_aux.part1_f_lt_q n t f q h2s hcov
  · exact PEqualNP.Outside.L_lib_2437_aux.part2_n_bound n t f q ht h2s hcov
  · exact PEqualNP.Outside.L_lib_2437_aux.part3_count_bound n t f q h2s hcov
  · exact PEqualNP.Outside.L_lib_2437_aux.part4_prob_bound n t f d ht h2s hnd

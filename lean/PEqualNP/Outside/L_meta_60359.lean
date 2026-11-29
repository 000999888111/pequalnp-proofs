import PEqualNP.Defs
import PEqualNP.Library.Helpers.GraphSampleDistance

namespace PEqualNP.Outside.L_meta_60359

open Finset

/- The matching design -/

def sg (b : Bool) : ℤ := if b then -1 else 1

def chi {t : ℕ} (y : Bool × (Fin t → Bool)) (l : ℕ) : ℤ :=
  sg y.1 * ∏ j : Fin t, sg (y.2 j && l.testBit j.val)

lemma sg_sq (b : Bool) : sg b * sg b = 1 := by cases b <;> simp [sg]

lemma chi_sq {t : ℕ} (y : Bool × (Fin t → Bool)) (l : ℕ) : chi y l * chi y l = 1 := by
  have h : (∏ j : Fin t, sg (y.2 j && l.testBit j.val)) *
      (∏ j : Fin t, sg (y.2 j && l.testBit j.val)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one (fun j _ => sg_sq _)
  unfold chi
  rw [mul_mul_mul_comm, sg_sq, h, one_mul]

lemma sum_chi1 {t : ℕ} (a : ℕ) : (∑ y : Bool × (Fin t → Bool), chi y a) = 0 := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro Y _
  simp [chi, sg]

lemma sum_chi3 {t : ℕ} (a b c : ℕ) :
    (∑ y : Bool × (Fin t → Bool), chi y a * chi y b * chi y c) = 0 := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro Y _
  simp [chi, sg]

lemma sum_chi2 {t : ℕ} (a b : ℕ) (h : ∃ j : Fin t, a.testBit j.val ≠ b.testBit j.val) :
    (∑ y : Bool × (Fin t → Bool), chi y a * chi y b) = 0 := by
  have key : (∑ Y : Fin t → Bool, ∏ j : Fin t,
      (sg (Y j && a.testBit j.val) * sg (Y j && b.testBit j.val))) = 0 := by
    rw [← Fintype.prod_sum (fun (j : Fin t) (v : Bool) =>
      sg (v && a.testBit j.val) * sg (v && b.testBit j.val))]
    obtain ⟨j, hj⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    rw [Fintype.sum_bool]
    revert hj
    cases a.testBit j.val <;> cases b.testBit j.val <;> simp [sg]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro y0 _
  rw [← key]
  apply Finset.sum_congr rfl
  intro Y _
  unfold chi
  rw [Finset.prod_mul_distrib]
  have := sg_sq y0
  simp only
  rw [mul_mul_mul_comm, this, one_mul]

section Design

variable (r : ℕ)

abbrev Q := Option (ZMod (2*r+3))

def pm (i : ZMod (2*r+3)) : Q r → Q r
  | none => some i
  | some x => if x = i then none else some (2*i - x)

lemma two_half : (2 : ZMod (2*r+3)) * ((r+2 : ℕ) : ZMod (2*r+3)) = 1 := by
  have h : ((2*r+3 : ℕ) : ZMod (2*r+3)) = 0 := ZMod.natCast_self _
  push_cast at h ⊢
  linear_combination h

lemma two_cancel (x y : ZMod (2*r+3)) (h : 2*x = 2*y) : x = y := by
  have e := two_half r
  linear_combination ((r+2 : ℕ) : ZMod (2*r+3)) * h - (x - y) * e

lemma pm_invol (i : ZMod (2*r+3)) (u : Q r) : pm r i (pm r i u) = u := by
  cases u with
  | none => simp [pm]
  | some x =>
    by_cases h : x = i
    · simp [pm, h]
    · have h2 : (2*i - x) ≠ i := by
        intro e
        apply h
        linear_combination -e
      simp [pm, h, h2]

lemma pm_ne (i : ZMod (2*r+3)) (u : Q r) : pm r i u ≠ u := by
  cases u with
  | none => simp [pm]
  | some x =>
    by_cases h : x = i
    · simp [pm, h]
    · simp only [pm, h, if_false, ne_eq, Option.some.injEq]
      intro e
      apply h
      apply two_cancel r
      linear_combination -e

lemma pm_unique (u v : Q r) (h : u ≠ v) : ∃ i0, ∀ i, pm r i u = v ↔ i = i0 := by
  cases u with
  | none =>
    cases v with
    | none => exact absurd rfl h
    | some y => exact ⟨y, fun i => by simp [pm]⟩
  | some x =>
    cases v with
    | none =>
      refine ⟨x, fun i => ?_⟩
      by_cases e : x = i
      · simp [pm, e]
      · simp [pm, e, Ne.symm e]
    | some y =>
      have hxy : x ≠ y := fun e => h (by rw [e])
      refine ⟨((r+2 : ℕ) : ZMod (2*r+3)) * (x+y), fun i => ?_⟩
      have e2 := two_half r
      by_cases e : x = i
      · subst e
        simp only [pm, if_true, reduceCtorEq, false_iff]
        intro c
        apply hxy
        apply two_cancel r
        linear_combination (4 : ZMod (2*r+3)) * c + 2 * (x+y) * e2
      · simp only [pm, e, if_false, Option.some.injEq]
        constructor
        · intro c
          apply two_cancel r
          linear_combination c - (x+y) * e2
        · intro c
          linear_combination (2 : ZMod (2*r+3)) * c + (x+y) * e2

noncomputable def en : Q r ≃ Fin (2*r+4) :=
  Fintype.equivFinOfCardEq (by simp [ZMod.card])

noncomputable def lab (i : ZMod (2*r+3)) (u : Q r) : ℕ := min (en r u).val (en r (pm r i u)).val

noncomputable def sig (i : ZMod (2*r+3)) (u : Q r) : ℤ :=
  if (en r u).val < (en r (pm r i u)).val then 1 else -1

abbrev tt : ℕ := Nat.log 2 (2*r+4) + 1

abbrev tau : ℕ := 2^(Nat.log 2 (2*r+4) - 1)

abbrev Yt := Bool × (Fin (tt r) → Bool)

lemma log_ge : 2 ≤ Nat.log 2 (2*r+4) :=
  Nat.le_log_of_pow_le (by norm_num) (by omega)

lemma card_Y : Fintype.card (Yt r) = 8 * tau r := by
  have h := log_ge r
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin, tt, tau]
  obtain ⟨s, hs⟩ : ∃ s, Nat.log 2 (2*r+4) = s+1 := ⟨Nat.log 2 (2*r+4) - 1, by omega⟩
  rw [hs, Nat.add_sub_cancel, pow_succ, pow_succ]
  ring

lemma tau_le : 8 * tau r ≤ 8 * (r+2) := by
  have h := log_ge r
  have h2 : 2 ^ Nat.log 2 (2*r+4) ≤ 2*r+4 := Nat.pow_log_le_self 2 (by omega)
  have h3 : 2 * tau r = 2 ^ Nat.log 2 (2*r+4) := by
    unfold tau
    rw [← pow_succ']
    congr 1
    omega
  omega

noncomputable def blk (i : ZMod (2*r+3)) (y : Yt r) : Finset (Q r) :=
  univ.filter (fun u => chi y (lab r i u) = sig r i u)

lemma sig_cases (i : ZMod (2*r+3)) (u : Q r) : sig r i u = 1 ∨ sig r i u = -1 := by
  unfold sig; split <;> simp

lemma chi_cases {t : ℕ} (y : Bool × (Fin t → Bool)) (l : ℕ) : chi y l = 1 ∨ chi y l = -1 :=
  mul_self_eq_one_iff.mp (chi_sq y l)

lemma ind (i : ZMod (2*r+3)) (y : Yt r) (u : Q r) :
    (2:ℤ) * (if u ∈ blk r i y then 1 else 0) = 1 + sig r i u * chi y (lab r i u) := by
  simp only [blk, mem_filter, mem_univ, true_and]
  rcases sig_cases r i u with a | a <;> rcases chi_cases y (lab r i u) with b | b <;>
    simp [a, b]

lemma lab_pm (i : ZMod (2*r+3)) (u : Q r) : lab r i (pm r i u) = lab r i u := by
  unfold lab; rw [pm_invol, min_comm]

lemma en_pm_ne (i : ZMod (2*r+3)) (u : Q r) : (en r u).val ≠ (en r (pm r i u)).val := by
  intro h
  exact pm_ne r i u ((en r).injective (Fin.ext h)).symm

lemma sig_pm (i : ZMod (2*r+3)) (u : Q r) : sig r i (pm r i u) = - sig r i u := by
  have h := en_pm_ne r i u
  unfold sig
  rw [pm_invol]
  rcases Nat.lt_or_gt_of_ne h with a | a
  · rw [if_pos a, if_neg (by omega)]
  · rw [if_neg (show ¬ (en r u).val < (en r (pm r i u)).val by omega), if_pos a]
    norm_num

lemma mem_pm (i : ZMod (2*r+3)) (y : Yt r) (u : Q r) :
    pm r i u ∈ blk r i y ↔ u ∉ blk r i y := by
  simp only [blk, mem_filter, mem_univ, true_and, lab_pm, sig_pm]
  rcases sig_cases r i u with a | a <;> rcases chi_cases y (lab r i u) with b | b <;>
    simp [a, b]

lemma card_blk (i : ZMod (2*r+3)) (y : Yt r) : (blk r i y).card = r+2 := by
  have h : (blk r i y).card = ((blk r i y)ᶜ).card := by
    apply Finset.card_bij' (fun u _ => pm r i u) (fun u _ => pm r i u)
    · intro u hu
      rw [mem_compl, mem_pm]
      exact not_not_intro hu
    · intro u hu
      rw [mem_pm]
      exact mem_compl.mp hu
    · intro u _; exact pm_invol r i u
    · intro u _; exact pm_invol r i u
  have h2 := card_add_card_compl (blk r i y)
  have h3 : Fintype.card (Q r) = 2*r+4 := by simp [ZMod.card]
  omega

lemma lab_lt (i : ZMod (2*r+3)) (u : Q r) : lab r i u < 2^(tt r) := by
  have h1 : lab r i u < 2*r+4 := lt_of_le_of_lt (min_le_left _ _) (en r u).isLt
  have h2 : 2*r+4 < 2^(tt r) := Nat.lt_pow_succ_log_self (by norm_num) _
  omega

lemma lab_bits (i : ZMod (2*r+3)) (u v : Q r) (h1 : u ≠ v) (h2 : pm r i u ≠ v) :
    ∃ j : Fin (tt r), (lab r i u).testBit j.val ≠ (lab r i v).testBit j.val := by
  have hne : lab r i u ≠ lab r i v := by
    intro h
    have key : ∀ w : Q r, ∃ w' : Q r, (w' = w ∨ w' = pm r i w) ∧ (en r w').val = lab r i w := by
      intro w
      unfold lab
      rcases le_total (en r w).val (en r (pm r i w)).val with a | a
      · exact ⟨w, Or.inl rfl, (min_eq_left a).symm⟩
      · exact ⟨_, Or.inr rfl, (min_eq_right a).symm⟩
    obtain ⟨a, ha, ea⟩ := key u
    obtain ⟨b, hb, eb⟩ := key v
    have hab : a = b := (en r).injective (Fin.ext (by rw [ea, eb, h]))
    subst hab
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact h1 (ha.symm.trans hb)
    · have e : u = pm r i v := ha.symm.trans hb
      apply h2
      rw [e, pm_invol]
    · exact h2 (ha.symm.trans hb)
    · have e : pm r i u = pm r i v := ha.symm.trans hb
      have := congrArg (pm r i) e
      rw [pm_invol, pm_invol] at this
      exact h1 this
  by_contra hc
  apply hne
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < tt r
  · by_contra d
    exact hc ⟨⟨j, hj⟩, d⟩
  · have hp : 2^(tt r) ≤ 2^j := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (lab_lt r i u) hp),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (lab_lt r i v) hp)]

noncomputable def cy (i : ZMod (2*r+3)) (S : Finset (Q r)) : ℕ :=
  (univ.filter (fun y : Yt r => S ⊆ blk r i y)).card

lemma cy_cast (i : ZMod (2*r+3)) (S : Finset (Q r)) :
    (cy r i S : ℤ) = ∑ y : Yt r, if S ⊆ blk r i y then 1 else 0 := by
  unfold cy
  rw [Finset.sum_boole]

lemma cy_zero (i : ZMod (2*r+3)) : cy r i ∅ = 8 * tau r := by
  simp [cy, ← card_Y]

lemma cy_one (i : ZMod (2*r+3)) (u : Q r) : cy r i {u} = 4 * tau r := by
  have h : (2:ℤ) * (cy r i {u} : ℤ) = 8 * tau r := by
    rw [cy_cast, Finset.mul_sum]
    have e : ∀ y : Yt r, (2:ℤ) * (if {u} ⊆ blk r i y then 1 else 0)
        = 1 + sig r i u * chi y (lab r i u) := by
      intro y
      rw [← ind r i y u]
      simp only [singleton_subset_iff]
    rw [Finset.sum_congr rfl (fun y _ => e y), Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_chi1, Finset.sum_const, card_univ, card_Y]
    simp
  omega

lemma cy_two (i : ZMod (2*r+3)) (u v : Q r) (huv : u ≠ v) :
    cy r i {u, v} = if pm r i u = v then 0 else 2 * tau r := by
  split
  · rename_i h
    unfold cy
    rw [card_eq_zero, filter_eq_empty_iff]
    intro y _ hs
    simp only [insert_subset_iff, singleton_subset_iff] at hs
    rw [← h, mem_pm] at hs
    exact hs.2 hs.1
  · rename_i h
    have hb := lab_bits r i u v huv h
    have key : (4:ℤ) * (cy r i {u, v} : ℤ) = 8 * tau r := by
      rw [cy_cast, Finset.mul_sum]
      have e : ∀ y : Yt r, (4:ℤ) * (if {u, v} ⊆ blk r i y then 1 else 0)
          = 1 + sig r i u * chi y (lab r i u) + sig r i v * chi y (lab r i v)
            + (sig r i u * sig r i v) * (chi y (lab r i u) * chi y (lab r i v)) := by
        intro y
        have a := ind r i y u
        have b := ind r i y v
        have c : (4:ℤ) * (if {u, v} ⊆ blk r i y then 1 else 0)
            = (2 * (if u ∈ blk r i y then 1 else 0)) * (2 * (if v ∈ blk r i y then 1 else 0)) := by
          simp only [insert_subset_iff, singleton_subset_iff]
          by_cases p : u ∈ blk r i y <;> by_cases q : v ∈ blk r i y <;> simp [p, q]
        rw [c, a, b]; ring
      rw [Finset.sum_congr rfl (fun y _ => e y)]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [sum_chi1, sum_chi1, sum_chi2 _ _ hb, Finset.sum_const, card_univ, card_Y]
      simp
    omega

lemma cy_three (i : ZMod (2*r+3)) (u v w : Q r) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    cy r i {u, v, w} =
      if pm r i u = v ∨ pm r i u = w ∨ pm r i v = w then 0 else tau r := by
  split
  · rename_i h
    unfold cy
    rw [card_eq_zero, filter_eq_empty_iff]
    intro y _ hs
    simp only [insert_subset_iff, singleton_subset_iff] at hs
    rcases h with h | h | h
    · rw [← h, mem_pm] at hs; exact hs.2.1 hs.1
    · rw [← h, mem_pm] at hs; exact hs.2.2 hs.1
    · rw [← h, mem_pm] at hs; exact hs.2.2 hs.2.1
  · rename_i h
    simp only [not_or] at h
    obtain ⟨h1, h2, h3⟩ := h
    have b1 := lab_bits r i u v huv h1
    have b2 := lab_bits r i u w huw h2
    have b3 := lab_bits r i v w hvw h3
    have key : (8:ℤ) * (cy r i {u, v, w} : ℤ) = 8 * tau r := by
      rw [cy_cast, Finset.mul_sum]
      have e : ∀ y : Yt r, (8:ℤ) * (if {u, v, w} ⊆ blk r i y then 1 else 0)
          = 1 + sig r i u * chi y (lab r i u) + sig r i v * chi y (lab r i v)
            + sig r i w * chi y (lab r i w)
            + (sig r i u * sig r i v) * (chi y (lab r i u) * chi y (lab r i v))
            + (sig r i u * sig r i w) * (chi y (lab r i u) * chi y (lab r i w))
            + (sig r i v * sig r i w) * (chi y (lab r i v) * chi y (lab r i w))
            + (sig r i u * sig r i v * sig r i w) *
              (chi y (lab r i u) * chi y (lab r i v) * chi y (lab r i w)) := by
        intro y
        have a := ind r i y u
        have b := ind r i y v
        have d := ind r i y w
        have c : (8:ℤ) * (if {u, v, w} ⊆ blk r i y then 1 else 0)
            = (2 * (if u ∈ blk r i y then 1 else 0)) * (2 * (if v ∈ blk r i y then 1 else 0))
              * (2 * (if w ∈ blk r i y then 1 else 0)) := by
          simp only [insert_subset_iff, singleton_subset_iff]
          by_cases p : u ∈ blk r i y <;> by_cases q : v ∈ blk r i y <;>
            by_cases s : w ∈ blk r i y <;> simp [p, q, s]
        rw [c, a, b, d]; ring
      rw [Finset.sum_congr rfl (fun y _ => e y)]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [sum_chi1, sum_chi1, sum_chi1, sum_chi2 _ _ b1, sum_chi2 _ _ b2, sum_chi2 _ _ b3,
        sum_chi3, Finset.sum_const, card_univ, card_Y]
      simp
    omega

def lam (s : ℕ) : ℤ :=
  if s = 0 then (2*r+3) * (8 * tau r) else if s = 1 then (2*r+3) * (4 * tau r)
  else if s = 2 then (2*r+2) * (2 * tau r) else 2*r * tau r

noncomputable def D : Multiset (Finset (Q r)) :=
  (univ : Finset (ZMod (2*r+3) × Yt r)).val.map (fun w => blk r w.1 w.2)

lemma D_count (S : Finset (Q r)) :
    (D r).countP (fun B => S ⊆ B) = ∑ i : ZMod (2*r+3), cy r i S := by
  unfold D cy
  rw [Multiset.countP_map, ← Finset.filter_val, Finset.card_val, Finset.card_filter,
    Fintype.sum_prod_type]
  exact Finset.sum_congr rfl (fun i _ => (Finset.card_filter _ _).symm)

lemma count_avoid (u v : Q r) (h : u ≠ v) :
    (univ.filter (fun i => pm r i u = v)).card = 1 := by
  obtain ⟨i0, hi⟩ := pm_unique r u v h
  rw [card_eq_one]
  exact ⟨i0, by ext i; simp [hi]⟩

lemma sum_avoid (u v : Q r) (h : u ≠ v) (c : ℤ) :
    (∑ i : ZMod (2*r+3), if pm r i u = v then c else 0) = c := by
  rw [← Finset.sum_filter, Finset.sum_const, count_avoid r u v h, one_smul]

lemma D_lam (S : Finset (Q r)) (hS : S.card ≤ 3) :
    (((D r).countP (fun B => S ⊆ B) : ℕ) : ℤ) = lam r S.card := by
  rw [D_count]
  have hc : Fintype.card (ZMod (2*r+3)) = 2*r+3 := ZMod.card _
  have h4 : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
  rcases h4 with h | h | h | h
  · rw [card_eq_zero] at h
    subst h
    simp only [cy_zero, Finset.sum_const, card_univ, hc, card_empty, lam, if_true, smul_eq_mul]
    push_cast; ring
  · rw [h]
    obtain ⟨u, rfl⟩ := card_eq_one.mp h
    simp only [cy_one, Finset.sum_const, card_univ, hc, lam, smul_eq_mul]
    simp
  · rw [h]
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp h
    have e : ∀ i : ZMod (2*r+3), ((cy r i {u, v} : ℕ) : ℤ)
        = 2 * tau r - (if pm r i u = v then 2 * (tau r : ℤ) else 0) := by
      intro i
      rw [cy_two r i u v huv]
      split <;> simp
    rw [Nat.cast_sum, Finset.sum_congr rfl (fun i _ => e i), Finset.sum_sub_distrib,
      sum_avoid r u v huv, Finset.sum_const, card_univ, hc]
    simp only [lam, nsmul_eq_mul]
    norm_num
    ring
  · rw [h]
    obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := card_eq_three.mp h
    have e : ∀ i : ZMod (2*r+3), ((cy r i {u, v, w} : ℕ) : ℤ)
        = tau r - (if pm r i u = v then (tau r : ℤ) else 0)
          - (if pm r i u = w then (tau r : ℤ) else 0)
          - (if pm r i v = w then (tau r : ℤ) else 0) := by
      intro i
      rw [cy_three r i u v w huv huw hvw]
      have x1 : pm r i u = v → pm r i u ≠ w := fun a b => hvw (a.symm.trans b)
      have x2 : pm r i u = v → pm r i v ≠ w := by
        intro a b
        rw [← a, pm_invol] at b
        exact huw b
      have x3 : pm r i u = w → pm r i v ≠ w := by
        intro a b
        rw [← a] at b
        have := congrArg (pm r i) b
        rw [pm_invol, pm_invol] at this
        exact huv this.symm
      by_cases a : pm r i u = v
      · rw [if_pos (Or.inl a), if_pos a, if_neg (x1 a), if_neg (x2 a)]; simp
      · by_cases b : pm r i u = w
        · rw [if_pos (Or.inr (Or.inl b)), if_neg a, if_pos b, if_neg (x3 b)]; simp
        · by_cases c : pm r i v = w
          · rw [if_pos (Or.inr (Or.inr c)), if_neg a, if_neg b, if_pos c]; simp
          · rw [if_neg (by tauto), if_neg a, if_neg b, if_neg c]; simp
    rw [Nat.cast_sum, Finset.sum_congr rfl (fun i _ => e i)]
    simp only [Finset.sum_sub_distrib]
    rw [sum_avoid r u v huv, sum_avoid r u w huw, sum_avoid r v w hvw,
      Finset.sum_const, card_univ, hc]
    simp only [lam, nsmul_eq_mul]
    norm_num
    ring

/- The four sizes -/

noncomputable def drop (B : Finset (Q r)) : Multiset (Finset (Q r)) :=
  B.val.map (fun u => B.erase u)

noncomputable def drop2 (B : Finset (Q r)) : Multiset (Finset (Q r)) :=
  (drop r B).bind (drop r)

noncomputable def grow (B : Finset (Q r)) : Multiset (Finset (Q r)) :=
  (Bᶜ).val.map (fun u => insert u B)

noncomputable def Des : Fin 4 → Multiset (Finset (Q r)) :=
  ![(D r).bind (grow r), D r, (D r).bind (drop r), (D r).bind (drop2 r)]

lemma countP_bind_cast {α β : Type} (s : Multiset α) (f : α → Multiset β) (p : β → Prop)
    [DecidablePred p] :
    (((s.bind f).countP p : ℕ) : ℤ) = (s.map (fun a => (((f a).countP p : ℕ) : ℤ))).sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih => simp [Multiset.countP_add, ih]

lemma drop_count (B S : Finset (Q r)) :
    (((drop r B).countP (fun X => S ⊆ X) : ℕ) : ℤ)
      = if S ⊆ B then (B.card : ℤ) - S.card else 0 := by
  unfold drop
  rw [Multiset.countP_map, ← Finset.filter_val, Finset.card_val]
  split
  · rename_i h
    have e : B.filter (fun u => S ⊆ B.erase u) = B \ S := by
      ext u
      simp only [mem_filter, mem_sdiff, subset_erase]
      tauto
    rw [e, card_sdiff_of_subset h, Nat.cast_sub (card_le_card h)]
  · rename_i h
    have e : B.filter (fun u => S ⊆ B.erase u) = ∅ := by
      rw [filter_eq_empty_iff]
      intro u _ c
      exact h (c.trans (erase_subset _ _))
    rw [e]; simp

lemma sum_ite_count (S : Finset (Q r)) (c : ℤ) :
    ((D r).map (fun B => if S ⊆ B then c else 0)).sum
      = (((D r).countP (fun B => S ⊆ B) : ℕ) : ℤ) * c := by
  induction D r using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.countP_cons]
    split <;> push_cast <;> ring

lemma card_D_mem (B : Finset (Q r)) (h : B ∈ D r) : B.card = r+2 := by
  unfold D at h
  obtain ⟨w, _, rfl⟩ := Multiset.mem_map.mp h
  exact card_blk r _ _

def al (e : Fin 4) (s : ℕ) : ℤ :=
  ![((r:ℤ)+2 - s) * lam r s + s * lam r (s-1), lam r s, ((r:ℤ)+2 - s) * lam r s,
    ((r:ℤ)+2 - s) * ((r:ℤ)+1 - s) * lam r s] e

lemma Des_count1 (S : Finset (Q r)) (hS : S.card ≤ 3) :
    (((Des r 1).countP (fun B => S ⊆ B) : ℕ) : ℤ) = al r 1 S.card := by
  show (((D r).countP (fun B => S ⊆ B) : ℕ) : ℤ) = lam r S.card
  exact D_lam r S hS

lemma Des_count2 (S : Finset (Q r)) (hS : S.card ≤ 3) :
    (((Des r 2).countP (fun B => S ⊆ B) : ℕ) : ℤ) = al r 2 S.card := by
  show ((((D r).bind (drop r)).countP (fun B => S ⊆ B) : ℕ) : ℤ)
    = ((r:ℤ)+2 - S.card) * lam r S.card
  have e : (D r).map (fun B => (((drop r B).countP (fun X => S ⊆ X) : ℕ) : ℤ))
      = (D r).map (fun B => if S ⊆ B then (r:ℤ)+2 - S.card else 0) := by
    apply Multiset.map_congr rfl
    intro B hB
    rw [drop_count, card_D_mem r B hB]
    push_cast; rfl
  rw [countP_bind_cast, e, sum_ite_count, D_lam r S hS, mul_comm]

lemma drop2_count (B S : Finset (Q r)) (hB : B.card = r+2) :
    (((drop2 r B).countP (fun X => S ⊆ X) : ℕ) : ℤ)
      = if S ⊆ B then ((r:ℤ)+2 - S.card) * ((r:ℤ)+1 - S.card) else 0 := by
  unfold drop2
  rw [countP_bind_cast]
  have e : (drop r B).map (fun C => (((drop r C).countP (fun X => S ⊆ X) : ℕ) : ℤ))
      = (drop r B).map (fun C => if S ⊆ C then (r:ℤ)+1 - S.card else 0) := by
    apply Multiset.map_congr rfl
    intro C hC
    unfold drop at hC
    obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp hC
    rw [drop_count, card_erase_of_mem (show u ∈ B from hu), hB]
    have : ((r+2-1 : ℕ) : ℤ) = (r:ℤ)+1 := by
      rw [show r+2-1 = r+1 by omega]; push_cast; rfl
    rw [this]
  have f : ∀ (s : Multiset (Finset (Q r))) (c : ℤ),
      (s.map (fun C => if S ⊆ C then c else 0)).sum
        = ((s.countP (fun C => S ⊆ C) : ℕ) : ℤ) * c := by
    intro s c
    induction s using Multiset.induction with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.countP_cons]
      split <;> push_cast <;> ring
  rw [e, f, drop_count, hB]
  split
  · push_cast; ring
  · simp

lemma Des_count3 (S : Finset (Q r)) (hS : S.card ≤ 3) :
    (((Des r 3).countP (fun B => S ⊆ B) : ℕ) : ℤ) = al r 3 S.card := by
  show ((((D r).bind (drop2 r)).countP (fun B => S ⊆ B) : ℕ) : ℤ)
    = ((r:ℤ)+2 - S.card) * ((r:ℤ)+1 - S.card) * lam r S.card
  have e : (D r).map (fun B => (((drop2 r B).countP (fun X => S ⊆ X) : ℕ) : ℤ))
      = (D r).map (fun B => if S ⊆ B then ((r:ℤ)+2 - S.card) * ((r:ℤ)+1 - S.card) else 0) := by
    apply Multiset.map_congr rfl
    intro B hB
    exact drop2_count r B S (card_D_mem r B hB)
  rw [countP_bind_cast, e, sum_ite_count, D_lam r S hS, mul_comm]

lemma grow_count (B S : Finset (Q r)) (hB : B.card = r+2) :
    (((grow r B).countP (fun X => S ⊆ X) : ℕ) : ℤ)
      = (if S ⊆ B then ((r:ℤ)+2 - S.card) else 0)
        + ∑ v ∈ S, (if S.erase v ⊆ B then (1:ℤ) else 0) := by
  have hc : (Bᶜ).card = r+2 := by
    rw [card_compl, hB]
    simp [ZMod.card]
    omega
  unfold grow
  rw [Multiset.countP_map, ← Finset.filter_val, Finset.card_val]
  by_cases h : S ⊆ B
  · rw [if_pos h]
    have e : (Bᶜ).filter (fun u => S ⊆ insert u B) = Bᶜ := by
      apply filter_true_of_mem
      intro u _
      exact h.trans (subset_insert _ _)
    have f : ∑ v ∈ S, (if S.erase v ⊆ B then (1:ℤ) else 0) = S.card := by
      rw [Finset.sum_congr rfl (fun v _ => if_pos ((erase_subset v S).trans h))]
      simp
    rw [e, f, hc]
    push_cast; ring
  · rw [if_neg h, zero_add, Finset.sum_boole]
    congr 1
    have key : ∀ v, v ∈ S → (S.erase v ⊆ B ↔ ∀ x ∈ S, x ≠ v → x ∈ B) := by
      intro v _
      constructor
      · intro a x hx ne
        exact a (mem_erase.mpr ⟨ne, hx⟩)
      · intro a x hx
        exact a x (mem_erase.mp hx).2 (mem_erase.mp hx).1
    apply congrArg
    ext u
    simp only [mem_filter, mem_compl]
    constructor
    · rintro ⟨hu, hs⟩
      obtain ⟨x, hx, hxB⟩ := not_subset.mp h
      have : x = u := by
        rcases mem_insert.mp (hs hx) with a | a
        · exact a
        · exact absurd a hxB
      subst this
      refine ⟨hx, (key x hx).mpr ?_⟩
      intro z hz ne
      rcases mem_insert.mp (hs hz) with a | a
      · exact absurd a ne
      · exact a
    · rintro ⟨hu, hs⟩
      have hs' := (key u hu).mp hs
      refine ⟨?_, ?_⟩
      · intro huB
        apply h
        intro x hx
        by_cases a : x = u
        · rw [a]; exact huB
        · exact hs' x hx a
      · intro x hx
        by_cases a : x = u
        · rw [a]; exact mem_insert_self _ _
        · exact mem_insert_of_mem (hs' x hx a)

lemma Des_count0 (S : Finset (Q r)) (hS : S.card ≤ 3) :
    (((Des r 0).countP (fun B => S ⊆ B) : ℕ) : ℤ) = al r 0 S.card := by
  show ((((D r).bind (grow r)).countP (fun B => S ⊆ B) : ℕ) : ℤ)
    = ((r:ℤ)+2 - S.card) * lam r S.card + S.card * lam r (S.card - 1)
  have e : (D r).map (fun B => (((grow r B).countP (fun X => S ⊆ X) : ℕ) : ℤ))
      = (D r).map (fun B => (if S ⊆ B then ((r:ℤ)+2 - S.card) else 0)
        + ∑ v ∈ S, (if S.erase v ⊆ B then (1:ℤ) else 0)) := by
    apply Multiset.map_congr rfl
    intro B hB
    exact grow_count r B S (card_D_mem r B hB)
  rw [countP_bind_cast, e, Multiset.sum_map_add, sum_ite_count, D_lam r S hS, mul_comm]
  congr 1
  have swap : ((D r).map (fun B => ∑ v ∈ S, (if S.erase v ⊆ B then (1:ℤ) else 0))).sum
      = ∑ v ∈ S, ((D r).map (fun B => if S.erase v ⊆ B then (1:ℤ) else 0)).sum := by
    generalize D r = M
    induction M using Multiset.induction with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Finset.sum_add_distrib]
      rw [ih]
  have each : ∀ v ∈ S, ((D r).map (fun B => if S.erase v ⊆ B then (1:ℤ) else 0)).sum
      = lam r (S.card - 1) := by
    intro v hv
    have hc : (S.erase v).card = S.card - 1 := card_erase_of_mem hv
    rw [sum_ite_count, D_lam r _ (by omega), hc, mul_one]
  rw [swap, Finset.sum_congr rfl each, Finset.sum_const, nsmul_eq_mul]

lemma Des_count (e : Fin 4) (S : Finset (Q r)) (hS : S.card ≤ 3) :
    (((Des r e).countP (fun B => S ⊆ B) : ℕ) : ℤ) = al r e S.card := by
  fin_cases e
  · exact Des_count0 r S hS
  · exact Des_count1 r S hS
  · exact Des_count2 r S hS
  · exact Des_count3 r S hS

lemma Des_card_mem (e : Fin 4) (G : Finset (Q r)) (h : G ∈ Des r e) :
    G.card + e.val = r+3 := by
  have dr : ∀ (B X : Finset (Q r)), X ∈ drop r B → X.card + 1 = B.card := by
    intro B X hX
    unfold drop at hX
    obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp hX
    exact card_erase_add_one (show u ∈ B from hu)
  fin_cases e
  · change G ∈ (D r).bind (grow r) at h
    obtain ⟨B, hB, hG⟩ := Multiset.mem_bind.mp h
    unfold grow at hG
    obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp hG
    have hu' : u ∉ B := mem_compl.mp hu
    rw [card_insert_of_notMem hu', card_D_mem r B hB]
    rfl
  · change G ∈ D r at h
    have := card_D_mem r G h
    simp
    omega
  · change G ∈ (D r).bind (drop r) at h
    obtain ⟨B, hB, hG⟩ := Multiset.mem_bind.mp h
    have a := dr B G hG
    have b := card_D_mem r B hB
    simp
    omega
  · change G ∈ (D r).bind (drop2 r) at h
    obtain ⟨B, hB, hG⟩ := Multiset.mem_bind.mp h
    unfold drop2 at hG
    obtain ⟨C, hC, hG⟩ := Multiset.mem_bind.mp hG
    have a := dr C G hG
    have c := dr B C hC
    have b := card_D_mem r B hB
    simp
    omega

end Design

/- The gadget -/

lemma sub_count {α : Type} [DecidableEq α] (H0 A : Finset α) (hA : A ⊆ H0) (e : ℕ) :
    ((H0.powersetCard e).filter (fun E => A ⊆ E)).card
      = if A.card ≤ e then (H0.card - A.card).choose (e - A.card) else 0 := by
  split
  · rename_i h
    rw [← card_sdiff_of_subset hA, ← card_powersetCard]
    apply Finset.card_bij' (fun E _ => E \ A) (fun X _ => X ∪ A)
    · intro E hE
      obtain ⟨hE1, hE2⟩ := mem_filter.mp hE
      obtain ⟨hs, hc⟩ := mem_powersetCard.mp hE1
      refine mem_powersetCard.mpr ⟨sdiff_subset_sdiff hs (Subset.refl _), ?_⟩
      rw [card_sdiff_of_subset hE2, hc]
    · intro X hX
      obtain ⟨hs, hc⟩ := mem_powersetCard.mp hX
      have dis : Disjoint X A := disjoint_of_subset_left hs sdiff_disjoint
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset (hs.trans sdiff_subset) hA, ?_⟩,
        subset_union_right⟩
      rw [card_union_of_disjoint dis, hc]
      omega
    · intro E hE
      exact sdiff_union_of_subset (mem_filter.mp hE).2
    · intro X hX
      obtain ⟨hs, _⟩ := mem_powersetCard.mp hX
      have dis : Disjoint X A := disjoint_of_subset_left hs sdiff_disjoint
      exact union_sdiff_cancel_right dis
  · rename_i h
    rw [card_eq_zero, filter_eq_empty_iff]
    intro E hE c
    have := card_le_card c
    rw [(mem_powersetCard.mp hE).2] at this
    exact h this

def eps (e : Fin 4) (p : ℕ) : ℤ :=
  if p ≤ e.val then ((3-p).choose (e.val - p) : ℤ) else 0

def mu (r : ℕ) : Fin 4 → ℕ := ![3*(r+1), (r+2)*(r+1), r+1, 3]

def wy (r : ℕ) : Fin 4 → ℕ :=
  ![(r+4)*(r^2+5*r+5), 3*(r+3)*(r+4), 3*(r+4)*(r^2+4*r+5), 2*(r+1)]

section Gadget

variable (r : ℕ) {K : ℕ} (H0 : Finset (Fin K)) (f : Q r ↪ Fin K)

noncomputable def inner (e : Fin 4) : Multiset (Finset (Fin K)) :=
  (H0.powersetCard e.val).val.bind (fun E => (Des r e).map (fun G => E ∪ G.map f))

noncomputable def fam (e : Fin 4) : Multiset (Finset (Fin K)) := mu r e • inner r H0 f e

noncomputable def gad : Multiset (Finset (Fin K)) := ∑ e : Fin 4, wy r e • fam r H0 f e

variable (hf : ∀ x, x ∈ H0 ↔ x ∉ Set.range f) (h3 : H0.card = 3)

include hf h3

lemma fam_count (e : Fin 4) (S : Finset (Fin K)) (hS : S.card ≤ 3) :
    (((fam r H0 f e).countP (fun F => S ⊆ F) : ℕ) : ℤ)
      = mu r e * (eps e (S ∩ H0).card * al r e (S \ H0).card) := by
  set S' : Finset (Q r) := univ.filter (fun u => f u ∈ S) with hS'
  have hmap : S'.map f = S \ H0 := by
    ext x
    simp only [mem_map, hS', mem_filter, mem_univ, true_and, mem_sdiff, hf, not_not,
      Set.mem_range]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨hu, u, rfl⟩
    · rintro ⟨hx, u, rfl⟩
      exact ⟨u, hx, rfl⟩
  have hc : S'.card = (S \ H0).card := by rw [← hmap, card_map]
  have hS'3 : S'.card ≤ 3 := by
    rw [hc]; exact (card_le_card sdiff_subset).trans hS
  have step : ∀ E ∈ (H0.powersetCard e.val).val,
      ((((Des r e).map (fun G => E ∪ G.map f)).countP (fun F => S ⊆ F) : ℕ) : ℤ)
        = if S ∩ H0 ⊆ E then al r e (S \ H0).card else 0 := by
    intro E hE
    have hEs : E ⊆ H0 := (mem_powersetCard.mp hE).1
    have iff1 : ∀ G : Finset (Q r), S ⊆ E ∪ G.map f ↔ S ∩ H0 ⊆ E ∧ S' ⊆ G := by
      intro G
      have notH : ∀ u : Q r, f u ∉ H0 := fun u h => (hf _).mp h ⟨u, rfl⟩
      constructor
      · intro h
        constructor
        · intro x hx
          obtain ⟨hxS, hxH⟩ := mem_inter.mp hx
          rcases mem_union.mp (h hxS) with a | a
          · exact a
          · obtain ⟨u, _, rfl⟩ := mem_map.mp a
            exact absurd hxH (notH u)
        · intro u hu
          have huS : f u ∈ S := (mem_filter.mp hu).2
          rcases mem_union.mp (h huS) with a | a
          · exact absurd (hEs a) (notH u)
          · exact (mem_map' f).mp a
      · rintro ⟨h1, h2⟩ x hx
        by_cases hxH : x ∈ H0
        · exact mem_union_left _ (h1 (mem_inter.mpr ⟨hx, hxH⟩))
        · have : x ∈ S'.map f := hmap ▸ mem_sdiff.mpr ⟨hx, hxH⟩
          exact mem_union_right _ (map_subset_map.mpr h2 this)
    rw [Multiset.countP_map]
    split
    · rename_i h
      rw [← hc, ← Des_count r e S' hS'3, Multiset.countP_eq_card_filter]
      congr 2
      apply Multiset.filter_congr
      intro G _
      rw [iff1]
      exact and_iff_right h
    · rename_i h
      have : (Des r e).filter (fun G => S ⊆ E ∪ G.map f) = 0 := by
        rw [Multiset.filter_eq_nil]
        intro G _ c
        exact h ((iff1 G).mp c).1
      rw [this]; simp
  have sumE : (((inner r H0 f e).countP (fun F => S ⊆ F) : ℕ) : ℤ)
      = eps e (S ∩ H0).card * al r e (S \ H0).card := by
    unfold inner
    rw [countP_bind_cast, Multiset.map_congr rfl step]
    change (∑ E ∈ H0.powersetCard e.val, if S ∩ H0 ⊆ E then al r e (S \ H0).card else 0) = _
    rw [← Finset.sum_filter, Finset.sum_const, sub_count H0 _ inter_subset_right, h3,
      nsmul_eq_mul]
    unfold eps
    split <;> simp
  unfold fam
  rw [Multiset.countP_nsmul, Nat.cast_mul, sumE]

end Gadget

def phi (t : ℕ) : ℤ := if t = 1 then 1 else if t = 3 then -1 else 0

def resp {K : ℕ} (M : Multiset (Finset (Fin K))) (H : Finset (Fin K)) : ℤ :=
  (M.map (fun F => phi (F ∩ H).card)).sum

def cn {K : ℕ} (M : Multiset (Finset (Fin K))) (S : Finset (Fin K)) : ℤ :=
  ((M.countP (fun F => S ⊆ F) : ℕ) : ℤ)

lemma resp_cn {K : ℕ} (M : Multiset (Finset (Fin K))) (a b c : Fin K)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    resp M {a, b, c} = cn M {a} + cn M {b} + cn M {c}
      - 2 * (cn M {a, b} + cn M {a, c} + cn M {b, c}) + 2 * cn M {a, b, c} := by
  induction M using Multiset.induction with
  | empty => simp [resp, cn]
  | cons F M ih =>
    have r1 : resp (F ::ₘ M) {a, b, c} = phi (F ∩ {a, b, c}).card + resp M {a, b, c} := by
      simp [resp]
    have c1 : ∀ S, cn (F ::ₘ M) S = cn M S + if S ⊆ F then 1 else 0 := by
      intro S
      unfold cn
      rw [Multiset.countP_cons]
      push_cast
      rfl
    have key : phi (F ∩ {a, b, c}).card
        = (if {a} ⊆ F then 1 else 0) + (if {b} ⊆ F then 1 else 0) + (if {c} ⊆ F then 1 else 0)
          - 2 * ((if {a, b} ⊆ F then 1 else 0) + (if {a, c} ⊆ F then 1 else 0)
            + (if {b, c} ⊆ F then 1 else 0)) + 2 * (if {a, b, c} ⊆ F then 1 else 0) := by
      rw [inter_comm, ← filter_mem_eq_inter, card_filter]
      rw [sum_insert (by simp [hab, hac]), sum_insert (by simp [hbc]), sum_singleton]
      simp only [insert_subset_iff, singleton_subset_iff]
      by_cases x : a ∈ F <;> by_cases y : b ∈ F <;> by_cases z : c ∈ F <;> simp [x, y, z, phi]
    rw [r1, ih, key]
    simp only [c1]
    ring

lemma resp_add {K : ℕ} (M N : Multiset (Finset (Fin K))) (H : Finset (Fin K)) :
    resp (M + N) H = resp M H + resp N H := by
  simp [resp]

lemma resp_nsmul {K : ℕ} (k : ℕ) (M : Multiset (Finset (Fin K))) (H : Finset (Fin K)) :
    resp (k • M) H = k * resp M H := by
  simp [resp, Multiset.map_nsmul, Multiset.sum_nsmul]

lemma resp_sum {K : ℕ} {ι : Type} (s : Finset ι) (M : ι → Multiset (Finset (Fin K)))
    (H : Finset (Fin K)) : resp (∑ i ∈ s, M i) H = ∑ i ∈ s, resp (M i) H := by
  classical
  induction s using Finset.induction with
  | empty => simp [resp]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, resp_add, ih]

def scale (r : ℕ) : ℤ := 3*(r+1)*(r+2)*((2*r+3)*(8*tau r))

def gg (r : ℕ) : ℤ := scale r * ((r+2)*(r+3)*(r+4))

def kap (r : ℕ) : ℤ := scale r * (((r:ℤ)+2)^3 + 6*((r:ℤ)+2)^2 + 9*((r:ℤ)+2) + 8)

section Gadget2

variable (r : ℕ) {K : ℕ} (H0 : Finset (Fin K)) (f : Q r ↪ Fin K)
variable (hf : ∀ x, x ∈ H0 ↔ x ∉ Set.range f) (h3 : H0.card = 3)

include hf h3

lemma gad_resp (H : Finset (Fin K)) (hH : H.card = 3) :
    resp (gad r H0 f) H = kap r - if H = H0 then gg r else 0 := by
  let C : Fin 4 → ℕ → ℕ → ℤ := fun e p q => mu r e * (eps e p * al r e q)
  have hc : ∀ (e : Fin 4) (S : Finset (Fin K)), S.card ≤ 3 → ∀ p q,
      (S ∩ H0).card = p → (S \ H0).card = q → cn (fam r H0 f e) S = C e p q := by
    intro e S hS p q hp hq
    unfold cn
    rw [fam_count r H0 f hf h3 e S hS, hp, hq]
  have gr : resp (gad r H0 f) H = ∑ e : Fin 4, (wy r e : ℤ) * resp (fam r H0 f e) H := by
    unfold gad
    rw [resp_sum]
    exact sum_congr rfl (fun e _ => resp_nsmul _ _ _)
  have ord : ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ H = {a, b, c} ∧
      ((a ∉ H0 ∧ b ∉ H0 ∧ c ∉ H0) ∨ (a ∈ H0 ∧ b ∉ H0 ∧ c ∉ H0) ∨
       (a ∈ H0 ∧ b ∈ H0 ∧ c ∉ H0) ∨ (a ∈ H0 ∧ b ∈ H0 ∧ c ∈ H0)) := by
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hH
    have perm : ∀ x y z : Fin K, x ≠ y → x ≠ z → y ≠ z → ({a, b, c} : Finset (Fin K)) = {x, y, z} →
        ((x ∉ H0 ∧ y ∉ H0 ∧ z ∉ H0) ∨ (x ∈ H0 ∧ y ∉ H0 ∧ z ∉ H0) ∨
        (x ∈ H0 ∧ y ∈ H0 ∧ z ∉ H0) ∨ (x ∈ H0 ∧ y ∈ H0 ∧ z ∈ H0)) →
        ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ({a, b, c} : Finset (Fin K)) = {x, y, z} ∧
        ((x ∉ H0 ∧ y ∉ H0 ∧ z ∉ H0) ∨ (x ∈ H0 ∧ y ∉ H0 ∧ z ∉ H0) ∨
        (x ∈ H0 ∧ y ∈ H0 ∧ z ∉ H0) ∨ (x ∈ H0 ∧ y ∈ H0 ∧ z ∈ H0)) :=
      fun x y z p q s t u => ⟨x, y, z, p, q, s, t, u⟩
    have s1 : ({a, b, c} : Finset (Fin K)) = {a, c, b} := by
      ext; simp only [mem_insert, mem_singleton]; tauto
    have s2 : ({a, b, c} : Finset (Fin K)) = {b, a, c} := by
      ext; simp only [mem_insert, mem_singleton]; tauto
    have s3 : ({a, b, c} : Finset (Fin K)) = {b, c, a} := by
      ext; simp only [mem_insert, mem_singleton]; tauto
    have s4 : ({a, b, c} : Finset (Fin K)) = {c, a, b} := by
      ext; simp only [mem_insert, mem_singleton]; tauto
    have s5 : ({a, b, c} : Finset (Fin K)) = {c, b, a} := by
      ext; simp only [mem_insert, mem_singleton]; tauto
    by_cases x : a ∈ H0 <;> by_cases y : b ∈ H0 <;> by_cases z : c ∈ H0
    · exact perm a b c hab hac hbc rfl (by tauto)
    · exact perm a b c hab hac hbc rfl (by tauto)
    · exact perm a c b hac hab hbc.symm s1 (by tauto)
    · exact perm a b c hab hac hbc rfl (by tauto)
    · exact perm b c a hbc hab.symm hac.symm s3 (by tauto)
    · exact perm b a c hab.symm hbc hac s2 (by tauto)
    · exact perm c a b hac.symm hbc.symm hab s4 (by tauto)
    · exact perm a b c hab hac hbc rfl (by tauto)
  obtain ⟨a, b, c, hab, hac, hbc, rfl, cases4⟩ := ord
  have l1 : ∀ x : Fin K, ({x} : Finset (Fin K)).card ≤ 3 := by simp
  have l2 : ∀ x y : Fin K, ({x, y} : Finset (Fin K)).card ≤ 3 :=
    fun x y => le_trans card_le_two (by norm_num)
  have l3 : ({a, b, c} : Finset (Fin K)).card ≤ 3 := card_le_three
  have eqH : ({a, b, c} : Finset (Fin K)) = H0 ↔ a ∈ H0 ∧ b ∈ H0 ∧ c ∈ H0 := by
    constructor
    · intro h; rw [← h]; simp
    · rintro ⟨x, y, z⟩
      apply eq_of_subset_of_card_le
      · simp [insert_subset_iff, x, y, z]
      · omega
  rw [gr]
  simp only [resp_cn _ a b c hab hac hbc]
  rcases cases4 with ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩
  · have v : ∀ e : Fin 4, cn (fam r H0 f e) {a} = C e 0 1 ∧ cn (fam r H0 f e) {b} = C e 0 1 ∧
        cn (fam r H0 f e) {c} = C e 0 1 ∧ cn (fam r H0 f e) {a, b} = C e 0 2 ∧
        cn (fam r H0 f e) {a, c} = C e 0 2 ∧ cn (fam r H0 f e) {b, c} = C e 0 2 ∧
        cn (fam r H0 f e) {a, b, c} = C e 0 3 := by
      intro e
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply hc <;>
        first
        | exact l1 _
        | exact l2 _ _
        | exact l3
        | simp [insert_inter_of_mem, insert_inter_of_notMem, singleton_inter_of_mem,
            singleton_inter_of_notMem, insert_sdiff_of_mem, insert_sdiff_of_notMem,
            sdiff_eq_self_of_disjoint, x, y, z, hab, hac, hbc]
    have ne : ¬ ({a, b, c} : Finset (Fin K)) = H0 := fun h => x (eqH.mp h).1
    rw [if_neg ne, Fin.sum_univ_four]
    simp only [v]
    simp [C, mu, wy, eps, al, lam, kap, scale, Nat.choose]
    ring
  · have v : ∀ e : Fin 4, cn (fam r H0 f e) {a} = C e 1 0 ∧ cn (fam r H0 f e) {b} = C e 0 1 ∧
        cn (fam r H0 f e) {c} = C e 0 1 ∧ cn (fam r H0 f e) {a, b} = C e 1 1 ∧
        cn (fam r H0 f e) {a, c} = C e 1 1 ∧ cn (fam r H0 f e) {b, c} = C e 0 2 ∧
        cn (fam r H0 f e) {a, b, c} = C e 1 2 := by
      intro e
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply hc <;>
        first
        | exact l1 _
        | exact l2 _ _
        | exact l3
        | simp [insert_inter_of_mem, insert_inter_of_notMem, singleton_inter_of_mem,
            singleton_inter_of_notMem, insert_sdiff_of_mem, insert_sdiff_of_notMem,
            sdiff_eq_self_of_disjoint, x, y, z, hab, hac, hbc]
    have ne : ¬ ({a, b, c} : Finset (Fin K)) = H0 := fun h => y (eqH.mp h).2.1
    rw [if_neg ne, Fin.sum_univ_four]
    simp only [v]
    simp [C, mu, wy, eps, al, lam, kap, scale, Nat.choose]
    ring
  · have v : ∀ e : Fin 4, cn (fam r H0 f e) {a} = C e 1 0 ∧ cn (fam r H0 f e) {b} = C e 1 0 ∧
        cn (fam r H0 f e) {c} = C e 0 1 ∧ cn (fam r H0 f e) {a, b} = C e 2 0 ∧
        cn (fam r H0 f e) {a, c} = C e 1 1 ∧ cn (fam r H0 f e) {b, c} = C e 1 1 ∧
        cn (fam r H0 f e) {a, b, c} = C e 2 1 := by
      intro e
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply hc <;>
        first
        | exact l1 _
        | exact l2 _ _
        | exact l3
        | simp [insert_inter_of_mem, insert_inter_of_notMem, singleton_inter_of_mem,
            singleton_inter_of_notMem, insert_sdiff_of_mem, insert_sdiff_of_notMem,
            sdiff_eq_self_of_disjoint, x, y, z, hab, hac, hbc]
    have ne : ¬ ({a, b, c} : Finset (Fin K)) = H0 := fun h => z (eqH.mp h).2.2
    rw [if_neg ne, Fin.sum_univ_four]
    simp only [v]
    simp [C, mu, wy, eps, al, lam, kap, scale, Nat.choose]
    ring
  · have v : ∀ e : Fin 4, cn (fam r H0 f e) {a} = C e 1 0 ∧ cn (fam r H0 f e) {b} = C e 1 0 ∧
        cn (fam r H0 f e) {c} = C e 1 0 ∧ cn (fam r H0 f e) {a, b} = C e 2 0 ∧
        cn (fam r H0 f e) {a, c} = C e 2 0 ∧ cn (fam r H0 f e) {b, c} = C e 2 0 ∧
        cn (fam r H0 f e) {a, b, c} = C e 3 0 := by
      intro e
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply hc <;>
        first
        | exact l1 _
        | exact l2 _ _
        | exact l3
        | simp [insert_inter_of_mem, insert_inter_of_notMem, singleton_inter_of_mem,
            singleton_inter_of_notMem, insert_sdiff_of_mem, insert_sdiff_of_notMem,
            sdiff_eq_self_of_disjoint, x, y, z, hab, hac, hbc]
    rw [if_pos (eqH.mpr ⟨x, y, z⟩), Fin.sum_univ_four]
    simp only [v]
    simp [C, mu, wy, eps, al, lam, kap, gg, scale, Nat.choose]
    ring

lemma gad_card_mem (F : Finset (Fin K)) (h : F ∈ gad r H0 f) : F.card = r+3 := by
  unfold gad at h
  obtain ⟨e, _, he⟩ := Multiset.mem_sum.mp h
  have h1 := Multiset.mem_of_mem_nsmul he
  have h2 := Multiset.mem_of_mem_nsmul h1
  unfold inner at h2
  obtain ⟨E, hE, hF⟩ := Multiset.mem_bind.mp h2
  obtain ⟨G, hG, rfl⟩ := Multiset.mem_map.mp hF
  obtain ⟨hEs, hEc⟩ := mem_powersetCard.mp hE
  have dis : Disjoint E (G.map f) := by
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨u, _, rfl⟩ := mem_map.mp hx'
    exact (hf _).mp (hEs hx) ⟨u, rfl⟩
  have := Des_card_mem r e G hG
  rw [card_union_of_disjoint dis, card_map, hEc]
  omega

lemma gad_card : (gad r H0 f).card ≤ (2*r+7)^10 := by
  set K' := 2*r+7 with hK
  have hK7 : 7 ≤ K' := by omega
  have famc : ∀ e : Fin 4, (fam r H0 f e).card ≤ K'^6 := by
    intro e
    have a := fam_count r H0 f hf h3 e ∅ (by simp)
    have b : (fam r H0 f e).countP (fun F => ∅ ⊆ F) = (fam r H0 f e).card := by
      rw [Multiset.countP_eq_card]
      intro F _
      exact empty_subset _
    have c : (mu r e : ℤ) * (eps e 0 * al r e 0) = scale r := by
      fin_cases e <;> simp [mu, eps, al, lam, scale, Nat.choose] <;> ring
    rw [b, empty_inter, empty_sdiff, card_empty, c] at a
    have d : (fam r H0 f e).card = 3*(r+1)*(r+2)*((2*r+3)*(8*tau r)) := by
      unfold scale at a
      exact_mod_cast a
    rw [d]
    have t := tau_le r
    have u1 : r+1 ≤ K' := by omega
    have u2 : r+2 ≤ K' := by omega
    have u3 : 2*r+3 ≤ K' := by omega
    have u4 : 8*tau r ≤ 4*K' := by omega
    calc 3*(r+1)*(r+2)*((2*r+3)*(8*tau r)) ≤ 3*K'*K'*(K'*(4*K')) := by gcongr
      _ = 12 * K'^4 := by ring
      _ ≤ K'^2 * K'^4 := Nat.mul_le_mul_right _ (by nlinarith)
      _ = K'^6 := by ring
  have wc : ∀ e : Fin 4, wy r e ≤ K'^3 := by
    intro e
    have p3 : K'^3 = 8*r^3+84*r^2+294*r+343 := by rw [hK]; ring
    rw [p3]
    fin_cases e <;> simp [wy] <;> nlinarith [sq_nonneg r, Nat.zero_le (r^3)]
  have tot : (gad r H0 f).card = ∑ e : Fin 4, wy r e * (fam r H0 f e).card := by
    unfold gad
    rw [Multiset.card_sum]
    exact sum_congr rfl (fun e _ => by simp [Multiset.card_nsmul])
  rw [tot]
  calc ∑ e : Fin 4, wy r e * (fam r H0 f e).card
      ≤ ∑ _e : Fin 4, K'^3 * K'^6 := sum_le_sum (fun e _ => Nat.mul_le_mul (wc e) (famc e))
    _ = 4 * K'^9 := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; ring
    _ ≤ K' * K'^9 := Nat.mul_le_mul_right _ (by omega)
    _ = K'^10 := by ring

end Gadget2

/- The rows for a family of forbidden triples -/

lemma rows_exist (r K : ℕ) (hK : K = 2*r+7) (N : Finset (Finset (Fin K)))
    (hN : ∀ H ∈ N, H.card = 3) :
    ∃ (R : Multiset (Finset (Fin K))) (a g : ℕ), R.card ≤ N.card * K^50 ∧ 0 < g ∧
      (N.Nonempty → g ≤ a) ∧ (∀ F ∈ R, F.card = r+3) ∧
      ∀ H : Finset (Fin K), H.card = 3 →
        (R.map (fun F => min (r+3 - (F ∩ H).card) (r+1 + (F ∩ H).card))).sum
          + (if H ∈ N then g else 0) = a := by
  have ex : ∀ H0 ∈ N, ∃ f : Q r ↪ Fin K, ∀ x, x ∈ H0 ↔ x ∉ Set.range f := by
    intro H0 h0
    have c : Fintype.card (Q r) = Fintype.card {x : Fin K // x ∈ H0ᶜ} := by
      rw [Fintype.card_coe, card_compl, hN H0 h0]
      simp [ZMod.card]
      omega
    obtain ⟨eq⟩ := Fintype.card_eq.mp c
    refine ⟨eq.toEmbedding.trans (Function.Embedding.subtype _), fun x => ?_⟩
    constructor
    · rintro hx ⟨u, hu⟩
      have : (eq u).val ∈ H0ᶜ := (eq u).property
      have e2 : (eq u).val = x := hu
      rw [e2, mem_compl] at this
      exact this hx
    · intro h
      by_contra hx
      apply h
      refine ⟨eq.symm ⟨x, mem_compl.mpr hx⟩, ?_⟩
      change (eq (eq.symm ⟨x, mem_compl.mpr hx⟩)).val = x
      rw [Equiv.apply_symm_apply]
  choose f hf using ex
  let R : Multiset (Finset (Fin K)) := ∑ H0 ∈ N.attach, gad r H0.val (f H0.val H0.property)
  have memR : ∀ F ∈ R, F.card = r+3 := by
    intro F hF
    obtain ⟨H0, _, h⟩ := Multiset.mem_sum.mp hF
    exact gad_card_mem r H0.val _ (hf _ H0.property) (hN _ H0.property) F h
  have cardR : R.card ≤ N.card * K^50 := by
    simp only [R, Multiset.card_sum]
    have : ∀ H0 ∈ N.attach, (gad r H0.val (f H0.val H0.property)).card ≤ K^50 := by
      intro H0 _
      refine (gad_card r H0.val _ (hf _ H0.property) (hN _ H0.property)).trans ?_
      rw [← hK]
      exact Nat.pow_le_pow_right (by omega) (by norm_num)
    refine (sum_le_sum this).trans ?_
    rw [sum_const, card_attach, smul_eq_mul]
  have respR : ∀ H : Finset (Fin K), H.card = 3 →
      resp R H = N.card * kap r - if H ∈ N then gg r else 0 := by
    intro H hH
    simp only [R]
    rw [resp_sum]
    have : ∀ H0 ∈ N.attach, resp (gad r H0.val (f H0.val H0.property)) H
        = kap r - if H = H0.val then gg r else 0 := by
      intro H0 _
      exact gad_resp r H0.val _ (hf _ H0.property) (hN _ H0.property) H hH
    rw [sum_congr rfl this, sum_sub_distrib, sum_const, card_attach, nsmul_eq_mul,
      sum_attach N (fun H0 => if H = H0 then gg r else 0), sum_ite_eq]
  have ggpos : 0 < gg r := by
    have : 0 < tau r := pow_pos (by norm_num) _
    unfold gg scale
    positivity
  have sumR : ∀ H : Finset (Fin K), H.card = 3 →
      (((R.map (fun F => min (r+3 - (F ∩ H).card) (r+1 + (F ∩ H).card))).sum : ℕ) : ℤ)
        = R.card * ((r:ℤ)+1) + resp R H := by
    intro H hH
    have gen : ∀ M : Multiset (Finset (Fin K)),
        (((M.map (fun F => min (r+3 - (F ∩ H).card) (r+1 + (F ∩ H).card))).sum : ℕ) : ℤ)
          = M.card * ((r:ℤ)+1) + resp M H := by
      intro M
      induction M using Multiset.induction with
      | empty => simp [resp]
      | cons F M ih =>
        have le3 : (F ∩ H).card ≤ 3 := hH ▸ card_le_card inter_subset_right
        have pt : ((min (r+3 - (F ∩ H).card) (r+1 + (F ∩ H).card) : ℕ) : ℤ)
            = (r:ℤ)+1 + phi (F ∩ H).card := by
          have h4 : (F ∩ H).card = 0 ∨ (F ∩ H).card = 1 ∨ (F ∩ H).card = 2 ∨
              (F ∩ H).card = 3 := by omega
          rcases h4 with h | h | h | h <;> rw [h]
          · rw [show min (r+3-0) (r+1+0) = r+1 by omega]; simp [phi]
          · rw [show min (r+3-1) (r+1+1) = r+2 by omega]; simp [phi]; ring
          · rw [show min (r+3-2) (r+1+2) = r+1 by omega]; simp [phi]
          · rw [show min (r+3-3) (r+1+3) = r by omega]; simp [phi]
        have rc : resp (F ::ₘ M) H = phi (F ∩ H).card + resp M H := by simp [resp]
        rw [Multiset.map_cons, Multiset.sum_cons, Nat.cast_add, ih, pt, rc, Multiset.card_cons]
        push_cast
        ring
    exact gen R
  let A : ℤ := R.card * ((r:ℤ)+1) + N.card * kap r
  have main : ∀ H : Finset (Fin K), H.card = 3 →
      (((R.map (fun F => min (r+3 - (F ∩ H).card) (r+1 + (F ∩ H).card))).sum : ℕ) : ℤ)
        + (if H ∈ N then gg r else 0) = A := by
    intro H hH
    rw [sumR H hH, respR H hH]
    simp only [A]
    ring
  have Apos : 0 ≤ A := by
    have : 0 ≤ kap r := by unfold kap scale; positivity
    simp only [A]
    positivity
  refine ⟨R, A.toNat, (gg r).toNat, cardR, by omega, ?_, memR, ?_⟩
  · rintro ⟨H, h⟩
    have m := main H (hN H h)
    rw [if_pos h] at m
    omega
  · intro H hH
    have m := main H hH
    by_cases h : H ∈ N
    · rw [if_pos h] at m ⊢
      omega
    · rw [if_neg h] at m ⊢
      omega

/- Sample margins -/

section Margins

variable {n : ℕ} (b : Fin n) (w : Finset (Fin n) → ℕ) (c : ℕ)

def rowsB : Finset (Finset (Fin n)) := univ.filter (fun x => b ∉ x)

def MM : ℕ := ∑ x ∈ rowsB b, min (w x) (w (insert b x))

lemma split_b (b : Fin n) (g : Finset (Fin n) → ℕ) :
    ∑ x, g x = ∑ x ∈ rowsB b, (g x + g (insert b x)) := by
  rw [sum_add_distrib, ← sum_filter_add_sum_filter_not univ (fun x : Finset (Fin n) => b ∉ x)]
  refine congrArg₂ (· + ·) rfl ?_
  symm
  refine Finset.sum_bij' (fun x _ => insert b x) (fun x _ => x.erase b) ?_ ?_ ?_ ?_ ?_
  · intro x _
    simp
  · intro x _
    simp [rowsB]
  · intro x hx
    exact erase_insert (mem_filter.mp hx).2
  · intro x hx
    exact insert_erase (not_not.mp (mem_filter.mp hx).2)
  · intro x _
    rfl

variable (hw : ∀ x, b ∉ x → w x + w (insert b x) = c)

include hw

lemma MM_le : 2 * MM b w ≤ (rowsB b).card * c := by
  unfold MM
  rw [mul_sum, ← smul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro x hx
  have := hw x (mem_filter.mp hx).2
  omega

lemma flip_case (q : Finset (Fin n) → Prop) [DecidablePred q]
    (hq : ∀ x, b ∉ x → (q (insert b x) ↔ ¬ q x)) :
    MM b w ≤ ∑ x ∈ univ.filter q, w x := by
  rw [sum_filter, split_b b]
  unfold MM
  apply sum_le_sum
  intro x hx
  have h := hq x (mem_filter.mp hx).2
  by_cases a : q x
  · rw [if_pos a]; omega
  · rw [if_neg a, if_pos (h.mpr a)]; omega

lemma same_case (q : Finset (Fin n) → Prop) [DecidablePred q] (i : Fin n) (hi : i ≠ b)
    (hq : ∀ x, b ∉ x → (q (insert b x) ↔ q x))
    (ht : ∀ x, i ∉ x → (q (insert i x) ↔ ¬ q x)) :
    MM b w ≤ ∑ x ∈ univ.filter q, w x := by
  have e : ∑ x ∈ univ.filter q, w x = ((rowsB b).filter q).card * c := by
    rw [sum_filter, split_b b, card_filter, sum_mul]
    apply sum_congr rfl
    intro x hx
    have hb := (mem_filter.mp hx).2
    have h := hq x hb
    by_cases a : q x
    · simp [a, h.mpr a, hw x hb]
    · simp [a, mt h.mp a]
  let tog : Finset (Fin n) → Finset (Fin n) := fun x => if i ∈ x then x.erase i else insert i x
  have tt' : ∀ x, tog (tog x) = x := by
    intro x
    by_cases h : i ∈ x
    · simp [tog, h, insert_erase h]
    · simp [tog, h]
  have trow : ∀ x ∈ rowsB b, tog x ∈ rowsB b := by
    intro x hx
    have hb := (mem_filter.mp hx).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    by_cases h : i ∈ x
    · simp [tog, h, hb]
    · simp [tog, h, hb, Ne.symm hi]
  have tq : ∀ x, q (tog x) ↔ ¬ q x := by
    intro x
    by_cases h : i ∈ x
    · have a := ht (x.erase i) (notMem_erase _ _)
      rw [insert_erase h] at a
      have : tog x = x.erase i := if_pos h
      rw [this, a, not_not]
    · have : tog x = insert i x := if_neg h
      rw [this]
      exact ht x h
  have half : ((rowsB b).filter q).card = ((rowsB b).filter (fun x => ¬ q x)).card := by
    apply Finset.card_bij' (fun x _ => tog x) (fun x _ => tog x)
    · intro x hx
      obtain ⟨h1, h2⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨trow x h1, fun h => (tq x).mp h h2⟩
    · intro x hx
      obtain ⟨h1, h2⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨trow x h1, (tq x).mpr h2⟩
    · intro x _; exact tt' x
    · intro x _; exact tt' x
  have tot := card_filter_add_card_filter_not (s := rowsB b) q
  have le := MM_le b w c hw
  have : (rowsB b).card = 2 * ((rowsB b).filter q).card := by omega
  rw [e]
  rw [this, mul_assoc] at le
  omega

lemma all_case (q : Finset (Fin n) → Prop) [DecidablePred q] (hq : ∀ x, q x) :
    MM b w ≤ ∑ x ∈ univ.filter q, w x := by
  rw [filter_true_of_mem (fun x _ => hq x), split_b b]
  unfold MM
  apply sum_le_sum
  intro x _
  omega

lemma pair_other (j : Fin n) (hj : j ≠ b) :
    MM b w ≤ ∑ x ∈ rowsB j, min (w x) (w (insert j x)) := by
  have rhs : ∑ x ∈ rowsB j, min (w x) (w (insert j x))
      = ∑ x ∈ (rowsB b).filter (fun x => j ∉ x),
          (min (w x) (w (insert j x)) +
            min (w (insert b x)) (w (insert j (insert b x)))) := by
    unfold rowsB
    rw [sum_filter, split_b b, sum_filter]
    unfold rowsB
    apply sum_congr rfl
    intro x _
    have : j ∉ insert b x ↔ j ∉ x := by simp [hj]
    by_cases h : j ∈ x
    · simp [h]
    · rw [if_pos h, if_pos (this.mpr h), if_pos h]
  have lhs : MM b w = ∑ x ∈ (rowsB b).filter (fun x => j ∉ x),
      (min (w x) (w (insert b x)) + min (w (insert j x)) (w (insert b (insert j x)))) := by
    unfold MM
    rw [sum_add_distrib, ← sum_filter_add_sum_filter_not (rowsB b) (fun x => j ∉ x)
      (fun x => min (w x) (w (insert b x)))]
    refine congrArg₂ (· + ·) rfl ?_
    refine Finset.sum_bij' (fun x _ => x.erase j) (fun x _ => insert j x) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨h1, _⟩ := mem_filter.mp hx
      have hb := (mem_filter.mp h1).2
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, notMem_erase _ _⟩
      exact fun h => hb (mem_erase.mp h).2
    · intro x hx
      obtain ⟨h1, _⟩ := mem_filter.mp hx
      have hb := (mem_filter.mp h1).2
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · simp [hb, Ne.symm hj]
      · simp
    · intro x hx
      exact insert_erase (not_not.mp (mem_filter.mp hx).2)
    · intro x hx
      exact erase_insert (mem_filter.mp hx).2
    · intro x hx
      have h : j ∈ x := not_not.mp (mem_filter.mp hx).2
      simp only [insert_erase h]
  rw [rhs, lhs]
  apply sum_le_sum
  intro x hx
  obtain ⟨h1, _⟩ := mem_filter.mp hx
  have hb := (mem_filter.mp h1).2
  have hb' : b ∉ insert j x := by simp [hb, Ne.symm hj]
  have a := hw x hb
  have d := hw _ hb'
  rw [Finset.insert_comm j b]
  omega

end Margins

/- The criterion -/

lemma valid_iff (n : ℕ) (b : Fin n) (w : Finset (Fin n) → ℕ) (c : ℕ)
    (hw : ∀ x, b ∉ x → w x + w (insert b x) = c) (D : ℕ) :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    let W := Finset (Fin n)
    let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
    let neg := fun (i : Fin n) (x : W) => !(bit i x)
    let raw : Finset (W → Bool) := {fun _ => false,fun _ => true} ∪ Finset.univ.image bit
    let need := Finset.univ.image neg
    let keeps := fun A : Finset W => ∀ (S : W) (p : Nat),
      let L := (raw ∪ S.image neg).toList
      (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.Monotone2 C ∧
        PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
        C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
          ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
      (∀ i : Fin n, i ∈ S) ∧ n-S.card ≤ p
    (∀ lost : W → Nat, (∑ x, lost x) < D →
      keeps (Finset.univ.filter (fun x => lost x < w x))) ↔ D ≤ MM b w := by
  intro W bit neg raw need keeps
  cases D with
  | zero => simp
  | succ d =>
    let A : Finset W := univ.filter (fun x => 0 < w x)
    have pos : ∀ u ∈ A, 0 < w u := fun u hu => (mem_filter.mp hu).2
    have trans1 : (∀ lost : W → Nat, (∑ x, lost x) < d+1 →
          keeps (Finset.univ.filter (fun x => lost x < w x))) ↔
        (∀ lost : W → Nat, A.sum lost ≤ d → keeps (A.filter (fun u => lost u < w u))) := by
      have filt : ∀ lost : W → Nat, A.filter (fun u => lost u < w u)
          = univ.filter (fun x => lost x < w x) := by
        intro lost
        ext x
        simp only [A, mem_filter, mem_univ, true_and]
        omega
      constructor
      · intro h lost hl
        let l2 : W → Nat := fun x => if x ∈ A then lost x else 0
        have s : (∑ x, l2 x) = A.sum lost := by
          simp only [l2]
          rw [sum_ite_mem, univ_inter]
        have f2 : univ.filter (fun x => l2 x < w x) = A.filter (fun u => lost u < w u) := by
          rw [filt]
          apply filter_congr
          intro x _
          by_cases hx : x ∈ A
          · simp only [l2, if_pos hx]
          · have : w x = 0 := by
              simp only [A, mem_filter, mem_univ, true_and] at hx
              omega
            simp [this]
        have := h l2 (by omega)
        rwa [f2] at this
      · intro h lost hl
        have le : A.sum lost ≤ ∑ x, lost x := sum_le_sum_of_subset (subset_univ _)
        have := h lost (by omega)
        rwa [filt] at this
    refine (show _ ↔ (∀ lost : W → Nat, A.sum lost ≤ d →
      keeps (A.filter (fun u => lost u < w u))) by convert trans1 using 8).trans ?_
    have crit := PEqualNP.GraphSampleDistance.criterion n n ∅ id Function.surjective_id
      (by simp) (by
        intro V
        constructor
        · intro _ i k h
          simp only [id] at h
          rw [h]
        · simp)
    dsimp only at crit
    specialize crit A w d pos
    simp only [image_empty, union_empty, card_empty, mul_zero, add_zero, id] at crit
    have pairsum : ∀ j : Fin n,
        ((A.filter (fun u => Disjoint u (univ.filter (fun i => i = j)) ∧
            u ∪ univ.filter (fun i => i = j) ∈ A)).sum
          (fun u => min (w u) (w (u ∪ univ.filter (fun i => i = j)))))
          = ∑ x ∈ rowsB j, min (w x) (w (insert j x)) := by
      intro j
      have s : univ.filter (fun i : Fin n => i = j) = {j} := by ext; simp
      have u : ∀ x : Finset (Fin n), x ∪ {j} = insert j x := by
        intro x; rw [union_comm, ← insert_eq]
      simp only [s, u, disjoint_singleton_right]
      apply sum_subset
      · intro x hx
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.1⟩
      · intro x hx hn
        have hj := (mem_filter.mp hx).2
        by_contra h
        apply hn
        have h1 : 0 < w x := by omega
        have h2 : 0 < w (insert j x) := by omega
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h1⟩, hj,
          mem_filter.mpr ⟨mem_univ _, h2⟩⟩
    have gapsum : ∀ (q : Finset (Fin n) → Prop) [DecidablePred q],
        (A.filter q).sum w = ∑ x ∈ univ.filter q, w x := by
      intro q _
      apply sum_subset
      · intro x hx
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
      · intro x hx hn
        have hq := (mem_filter.mp hx).2
        by_contra h
        apply hn
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, Nat.pos_of_ne_zero h⟩, hq⟩
    have keq : ∀ B : Finset W, keeps B ↔ ∀ (S : W) (p : Nat),
        (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧
          PEqualNP.MetaComplexity.NestedCover.ReadsBack
            ((({fun _ : W => false, fun _ : W => true} : Finset (W → Bool)) ∪
              univ.image (fun i u => decide (i ∈ u)) ∪
              S.image (fun i u => decide (i ∉ u))).toList).length C ∧
          C.output < ((({fun _ : W => false, fun _ : W => true} : Finset (W → Bool)) ∪
              univ.image (fun i u => decide (i ∈ u)) ∪
              S.image (fun i u => decide (i ∉ u))).toList).length + C.size ∧ C.size ≤ p ∧
          ∀ f ∈ (univ.image (fun (i : Fin n) (x : Fin n → Bool) => !(x i))).image
              (fun (f : (Fin n → Bool) → Bool) (u : W) => f (fun i => decide (i ∈ u))),
            ∃ j < ((({fun _ : W => false, fun _ : W => true} : Finset (W → Bool)) ∪
              univ.image (fun i u => decide (i ∈ u)) ∪
              S.image (fun i u => decide (i ∉ u))).toList).length + C.size, ∀ u ∈ B,
              (C.wires (((({fun _ : W => false, fun _ : W => true} : Finset (W → Bool)) ∪
                univ.image (fun i u => decide (i ∈ u)) ∪
                S.image (fun i u => decide (i ∉ u))).toList).map (fun g => g u))).getD j false
                = f u) ↔
        (∀ j, ∃ i ∈ S, i = j) ∧ n - S.card ≤ p := by
      intro B
      have negeq : ∀ S : W, S.image neg = S.image (fun i u => decide (i ∉ u)) := by
        intro S
        apply image_congr
        intro i _
        funext u
        simp [neg, bit, decide_not]
      have needeq : need = (univ.image (fun (i : Fin n) (x : Fin n → Bool) => !(x i))).image
          (fun (f : (Fin n → Bool) → Bool) (u : W) => f (fun i => decide (i ∈ u))) := by
        ext f
        simp [need, neg, bit]
        refine exists_congr (fun a => ?_)
        apply Eq.congr_left
        funext x
        congr 1
        exact decide_eq_decide.mpr Iff.rfl
      have cov : ∀ S : W, (∀ j, ∃ i ∈ S, i = j) ↔ ∀ i, i ∈ S := by
        intro S
        simp
      simp only [keeps]
      refine forall_congr' (fun S => forall_congr' (fun p => ?_))
      rw [cov, ← needeq, ← negeq]
      simp only [raw, bit]
      congr! 20
      all_goals first
        | (funext x; exact decide_eq_decide.mpr Iff.rfl)
        | (ext f
           simp only [mem_union, mem_insert, mem_singleton, mem_image, mem_univ, true_and]
           try
             (refine or_congr Iff.rfl (exists_congr (fun a => ?_))
              apply Eq.congr_left
              funext x
              exact decide_eq_decide.mpr Iff.rfl))
    have crit' : (∀ lost : W → Nat, A.sum lost ≤ d → keeps (A.filter (fun u => lost u < w u)))
        ↔ _ := (forall_congr' (fun lost => imp_congr_right (fun _ => keq _))).trans (by
          convert crit using 8)
    rw [crit']
    clear crit crit' keq
    constructor
    · rintro ⟨h, _, _⟩
      have := h b
      rw [pairsum] at this
      unfold MM
      omega
    · intro hd
      have big : ∀ (q : Finset (Fin n) → Prop) [DecidablePred q],
          MM b w ≤ ∑ x ∈ univ.filter q, w x → d < (A.filter q).sum w := by
        intro q _ h
        rw [gapsum]
        omega
      have mar : ∀ f g : (Fin n → Bool) → Bool,
          (∀ (q : Finset (Fin n) → Prop) [DecidablePred q],
            (∀ x, q x ↔ f (fun i => decide (i ∈ x)) ≠ g (fun i => decide (i ∈ x))) →
            MM b w ≤ ∑ x ∈ univ.filter q, w x) →
          d < (A.filter (fun u => f (fun i => decide (i ∈ u)) ≠ g (fun i => decide (i ∈ u)))).sum w :=
        fun f g h => big _ (h _ (fun _ => Iff.rfl))
      have memne : ∀ (i : Fin n) (x : Finset (Fin n)) (j : Fin n), i ≠ j →
          (i ∈ insert j x ↔ i ∈ x) := by
        intro i x j h
        simp [h]
      have two : ∀ (i k : Fin n), i ≠ k → ∀ (q : Finset (Fin n) → Prop) [DecidablePred q],
          ((∀ x, q x ↔ (i ∈ x ↔ k ∈ x)) ∨ (∀ x, q x ↔ ¬ (i ∈ x ↔ k ∈ x))) →
          MM b w ≤ ∑ x ∈ univ.filter q, w x := by
        intro i k hik q _ hq
        have inv : ∀ (x : Finset (Fin n)) (j : Fin n), j ∉ x → (j = i ∨ j = k) →
            (q (insert j x) ↔ ¬ q x) := by
          intro x j hj h
          have key : (i ∈ insert j x ↔ k ∈ insert j x) ↔ ¬ (i ∈ x ↔ k ∈ x) := by
            rcases h with h | h
            · rw [h] at hj ⊢
              rw [memne k x i (Ne.symm hik)]
              simp [hj]
            · rw [h] at hj ⊢
              rw [memne i x k hik]
              simp [hj]
          rcases hq with hq | hq
          · rw [hq, hq, key]
          · rw [hq, hq, key]
        have stay : ∀ (x : Finset (Fin n)) (j : Fin n), i ≠ j → k ≠ j →
            (q (insert j x) ↔ q x) := by
          intro x j h1 h2
          rcases hq with hq | hq <;> rw [hq, hq, memne i x j h1, memne k x j h2]
        by_cases h1 : i = b
        · exact flip_case b w c hw q (fun x hx => inv x b hx (Or.inl h1.symm))
        by_cases h2 : k = b
        · exact flip_case b w c hw q (fun x hx => inv x b hx (Or.inr h2.symm))
        refine same_case b w c hw q i h1 (fun x _ => stay x b h1 h2)
          (fun x hx => inv x i hx (Or.inl rfl))
      have one : ∀ (i : Fin n) (q : Finset (Fin n) → Prop) [DecidablePred q],
          ((∀ x, q x ↔ i ∈ x) ∨ (∀ x, q x ↔ i ∉ x)) →
          MM b w ≤ ∑ x ∈ univ.filter q, w x := by
        intro i q _ hq
        have inv : ∀ (x : Finset (Fin n)), i ∉ x → (q (insert i x) ↔ ¬ q x) := by
          intro x hx
          rcases hq with hq | hq <;> rw [hq, hq] <;> simp [hx]
        by_cases h1 : i = b
        · exact flip_case b w c hw q (fun x hx => by
            have := inv x (h1 ▸ hx)
            rwa [h1] at this)
        refine same_case b w c hw q i h1 (fun x _ => ?_) inv
        rcases hq with hq | hq <;> rw [hq, hq, memne i x b h1]
      refine ⟨?_, ?_, ?_⟩
      · intro j
        rw [pairsum]
        by_cases h : j = b
        · rw [h]; unfold MM at hd; omega
        · have := pair_other b w c hw j h
          omega
      · intro f hf g hg ne
        obtain ⟨i, _, rfl⟩ := mem_image.mp hf
        obtain ⟨k, _, rfl⟩ := mem_image.mp hg
        have hik : i ≠ k := fun h => ne (by rw [h])
        apply mar
        intro q _ hq
        apply two i k hik q
        right
        intro x
        rw [hq]
        by_cases a : i ∈ x <;> by_cases e : k ∈ x <;> simp [a, e]
      · intro f hf g hg
        obtain ⟨i, _, rfl⟩ := mem_image.mp hf
        apply mar
        intro q _ hq
        rcases mem_union.mp hg with hg | hg
        · rcases mem_insert.mp hg with rfl | hg
          · apply one i q
            right
            intro x
            rw [hq]
            by_cases a : i ∈ x <;> simp [a]
          · rw [mem_singleton] at hg
            subst hg
            apply one i q
            left
            intro x
            rw [hq]
            by_cases a : i ∈ x <;> simp [a]
        · obtain ⟨k, _, rfl⟩ := mem_image.mp hg
          by_cases hik : i = k
          · apply all_case b w c hw q
            intro x
            rw [hq, hik]
            by_cases a : k ∈ x <;> simp [a]
          · apply two i k hik q
            left
            intro x
            rw [hq]
            by_cases a : i ∈ x <;> by_cases e : k ∈ x <;> simp [a, e]

/- Placing the rows -/

lemma place {α : Type} (P : ℕ) (R : Multiset (Finset α)) (hR : R.card + 1 ≤ P) :
    ∃ (T : Finset (Fin P)) (z : Fin P) (F : Fin P → Finset α),
      T.card = R.card + 1 ∧ z ∈ T ∧ F z = ∅ ∧ (∀ j ∈ T, j ≠ z → F j ∈ R) ∧
      (∀ j, j ∉ T → F j = ∅) ∧
      ∀ h : Finset α → ℕ, ∑ j ∈ T.erase z, h (F j) = (R.map h).sum := by
  obtain ⟨l, rfl⟩ : ∃ l : List (Finset α), R = (l : Multiset (Finset α)) :=
    ⟨R.toList, (Multiset.coe_toList R).symm⟩
  simp only [Multiset.coe_card] at hR ⊢
  let emb : Fin l.length → Fin P := fun i => ⟨i.val+1, by omega⟩
  have inj : Function.Injective emb := by
    intro i j h
    have := congrArg Fin.val h
    simp only [emb] at this
    exact Fin.ext (by omega)
  let F : Fin P → Finset α := fun j =>
    if h : 0 < j.val ∧ j.val - 1 < l.length then l[j.val-1]'h.2 else ∅
  let z : Fin P := ⟨0, by omega⟩
  have znot : z ∉ univ.image emb := by
    rw [mem_image]
    rintro ⟨i, _, h⟩
    have := congrArg Fin.val h
    simp [emb, z] at this
  have Femb : ∀ i : Fin l.length, F (emb i) = l[i.val] := by
    intro i
    have h : 0 < (emb i).val ∧ (emb i).val - 1 < l.length := by
      simp only [emb]
      omega
    simp only [F, dif_pos h]
    simp [emb]
  refine ⟨insert z (univ.image emb), z, F, ?_, mem_insert_self _ _, ?_, ?_, ?_, ?_⟩
  · rw [card_insert_of_notMem znot, card_image_of_injective _ inj, card_univ, Fintype.card_fin]
  · simp [F, z]
  · intro j hj ne
    rcases mem_insert.mp hj with h | h
    · exact absurd h ne
    · obtain ⟨i, _, rfl⟩ := mem_image.mp h
      rw [Femb]
      exact Multiset.mem_coe.mpr (List.getElem_mem _)
  · intro j hj
    simp only [F]
    split
    · rename_i h
      exfalso
      apply hj
      apply mem_insert_of_mem
      refine mem_image.mpr ⟨⟨j.val-1, h.2⟩, mem_univ _, Fin.ext ?_⟩
      simp only [emb]
      omega
    · rfl
  · intro h
    rw [erase_insert znot, sum_image inj.injOn]
    simp only [Femb, Multiset.map_coe, Multiset.sum_coe]
    exact Fin.sum_univ_fun_getElem l h

end PEqualNP.Outside.L_meta_60359

open PEqualNP.Outside.L_meta_60359 in
set_option maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_meta_60359 :
    ∀ n : Nat,
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let W := Finset (Fin n)
  let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
  let neg := fun (i : Fin n) (x : W) => !(bit i x)
  let raw : Finset (W → Bool) := {fun _ => false,fun _ => true} ∪ Finset.univ.image bit
  let need := Finset.univ.image neg
  let keeps := fun A : Finset W => ∀ (S : W) (p : Nat),
    let L := (raw ∪ S.image neg).toList
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
    (∀ i : Fin n, i ∈ S) ∧ n-S.card ≤ p
  let valid := fun (D : Nat) (w : W → Nat) =>
    ∀ lost : W → Nat, (∑ x, lost x) < D →
      keeps (Finset.univ.filter (fun x => lost x < w x))

  ∀ b : Fin n,
    let P := 2^(n-1)
    ∀ row : Fin P ≃ {x : W // b ∉ x},
      let lo := fun j : Fin P => (row j).val
      let hi := fun j : Fin P => insert b (lo j)
      let block := fun c : Finset (Fin P) => c.image lo ∪ (Finset.univ \ c).image hi
      ∀ k : Nat, 3 ≤ k →
        let K := 2*k+1
        ∀ N : Finset (Finset (Fin K)), (∀ H ∈ N, H.card = 3) →
          let cap := 1+N.card*K^50
          cap ≤ P →
          ∃ (T : Finset (Fin P)) (z : Fin P) (F : Fin P → Finset (Fin K)) (a g : Nat),
            T.card ≤ cap ∧ z ∈ T ∧ F z = ∅ ∧ 0 < g ∧
            (N.Nonempty → g ≤ a) ∧
            (∀ j ∈ T, j ≠ z → (F j).card = k) ∧ (∀ j : Fin P, j ∉ T → F j = ∅) ∧
            ∀ B : Finset (Fin K), B.card = k →
              let C := fun i : Fin K => Finset.univ.filter (fun j : Fin P =>
                if j = z then i ∈ B else i ∈ F j)
              let works := fun (H : Finset (Fin K)) (d : Nat) => valid d (fun x =>
                (Finset.univ.filter (fun i : Fin K => i ∉ H ∧ x ∈ block (C i))).card)
              (∀ (H : Finset (Fin K)) (d : Nat), H.card = 3 →
                let j := (H ∩ B).card
                (works H d ↔ d+(if H ∈ N then g else 0) ≤ a+min (k-j) (k+1-(3-j)))) ∧
              ((∀ H : Finset (Fin K), H.card = 3 → works H (a+(k-2)-g)) ↔
                ∀ H ∈ N, ¬ H ⊆ B) := by
  intro n W bit neg raw need keeps valid b P row lo hi block k hk K N hN cap hcap
  obtain ⟨r, rfl⟩ : ∃ r, k = r+3 := ⟨k-3, by omega⟩
  have hKr : K = 2*r+7 := by simp only [K]; omega
  obtain ⟨R, a, g, hRc, hg, hga, hRk, hRs⟩ := rows_exist r K hKr N hN
  have hRP : R.card + 1 ≤ P := by
    have : R.card + 1 ≤ cap := by simp only [cap]; omega
    omega
  obtain ⟨T, z, F, hT, hz, hFz, hFT, hFn, hsum⟩ := place P R hRP
  refine ⟨T, z, F, a, g, by simp only [cap]; omega, hz, hFz, hg, hga,
    fun j hj ne => hRk _ (hFT j hj ne), hFn, ?_⟩
  intro B hB C works
  have main : ∀ (H : Finset (Fin K)) (d : Nat), H.card = 3 →
      (works H d ↔ d+(if H ∈ N then g else 0) ≤
        a+min (r+3-(H ∩ B).card) (r+3+1-(3-(H ∩ B).card))) := by
    intro H d hH
    let G : Fin P → Finset (Fin K) := fun j => if j = z then B else F j
    let w : Finset (Fin n) → ℕ :=
      letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
      fun x => (Finset.univ.filter (fun i : Fin K => i ∉ H ∧ x ∈ block (C i))).card
    have hi_eq : ∀ j, hi j = insert b (lo j) := fun j => by
      simp only [hi]
      congr
      exact Subsingleton.elim _ _
    have memC : ∀ (i : Fin K) (j : Fin P), j ∈ C i ↔ i ∈ G j := by
      intro i j
      simp only [C, G, Finset.mem_filter, Finset.mem_univ, true_and]
      split <;> rfl
    have lob : ∀ j, b ∉ lo j := fun j => (row j).property
    have loinj : ∀ j j', lo j = lo j' → j = j' :=
      fun j j' h => row.injective (Subtype.ext h)
    have hiinj : ∀ j j', hi j = hi j' → j = j' := by
      intro j j' h
      apply loinj
      rw [hi_eq, hi_eq] at h
      have := congrArg (fun s => s.erase b) h
      simpa only [Finset.erase_insert (lob _)] using this
    have blo : ∀ (c : Finset (Fin P)) (j : Fin P), lo j ∈ block c ↔ j ∈ c := by
      intro c j
      simp only [block, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (⟨j', h, e⟩ | ⟨j', _, e⟩)
        · rw [← loinj _ _ e]; exact h
        · exfalso
          apply lob j
          rw [← e, hi_eq]
          exact Finset.mem_insert_self _ _
      · intro h
        exact Or.inl ⟨j, h, rfl⟩
    have bhi : ∀ (c : Finset (Fin P)) (j : Fin P), hi j ∈ block c ↔ j ∉ c := by
      intro c j
      simp only [block, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (⟨j', _, e⟩ | ⟨j', h, e⟩)
        · exfalso
          apply lob j'
          rw [e, hi_eq]
          exact Finset.mem_insert_self _ _
        · rw [← hiinj _ _ e]
          simp only [Finset.mem_sdiff] at h
          exact h.2
      · intro h
        exact Or.inr ⟨j, by simp [h], rfl⟩
    have wlo : ∀ j, w (lo j) = (G j \ H).card := by
      intro j
      simp only [w]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, blo, memC]
      exact and_comm
    have whi : ∀ j, w (hi j) + (G j \ H).card = 2*r+4 := by
      intro j
      have e : w (hi j) = ((Finset.univ \ H) \ G j).card := by
        simp only [w]
        congr 1
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, bhi, memC]
      have e2 : (Finset.univ \ H) ∩ G j = G j \ H := by
        ext i
        simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
        exact and_comm
      have s := Finset.card_sdiff_add_card_inter (Finset.univ \ H) (G j)
      rw [e2, Finset.card_sdiff_of_subset (Finset.subset_univ H), Finset.card_univ,
        Fintype.card_fin, hH] at s
      omega
    have rowx : ∀ x : Finset (Fin n), b ∉ x → ∃ j, lo j = x := by
      intro x hx
      refine ⟨row.symm ⟨x, hx⟩, ?_⟩
      simp only [lo, Equiv.apply_symm_apply]
    have hw : ∀ x, b ∉ x → w x + w (insert b x) = 2*r+4 := by
      intro x hx
      obtain ⟨j, rfl⟩ := rowx x hx
      have h1 := wlo j
      have h2 := whi j
      rw [← hi_eq]
      omega
    have v := valid_iff n b w (2*r+4) hw d
    have vv : works H d ↔ d ≤ MM b w := v
    have Msum : MM b w = ∑ j : Fin P, min ((G j \ H).card) (2*r+4 - (G j \ H).card) := by
      unfold MM
      symm
      apply Finset.sum_bij (fun j _ => lo j)
      · intro j _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lob j⟩
      · intro j _ j' _ h
        exact loinj _ _ h
      · intro x hx
        obtain ⟨j, hj⟩ := rowx x (Finset.mem_filter.mp hx).2
        exact ⟨j, Finset.mem_univ _, hj⟩
      · intro j _
        have h1 := wlo j
        have h2 := whi j
        change _ = min (w (lo j)) (w _)
        rw [← hi_eq]
        congr 1
        · exact h1.symm
        · omega
    let h : Finset (Fin K) → ℕ := fun X =>
      min (r+3 - (X ∩ H).card) (r+1 + (X ∩ H).card)
    have term : ∀ X : Finset (Fin K), X.card = r+3 →
        min ((X \ H).card) (2*r+4 - (X \ H).card) = h X := by
      intro X hX
      have s := Finset.card_sdiff_add_card_inter X H
      have le : (X ∩ H).card ≤ 3 := hH ▸ Finset.card_le_card Finset.inter_subset_right
      simp only [h]
      omega
    have Gz : G z = B := if_pos rfl
    have Tsum : MM b w = h B + (R.map h).sum := by
      have out : ∑ j : Fin P, min ((G j \ H).card) (2*r+4 - (G j \ H).card)
          = ∑ j ∈ T, min ((G j \ H).card) (2*r+4 - (G j \ H).card) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ hj
        have ne : j ≠ z := fun e => hj (e ▸ hz)
        have : G j = ∅ := by
          simp only [G, if_neg ne]
          exact hFn j hj
        simp [this]
      rw [Msum, out, ← Finset.add_sum_erase T _ hz, Gz, term B hB, ← hsum h]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      obtain ⟨ne, hjT⟩ := Finset.mem_erase.mp hj
      have : G j = F j := if_neg ne
      rw [this]
      exact term _ (hRk _ (hFT j hjT ne))
    have hBv : h B = min (r+3-(H ∩ B).card) (r+3+1-(3-(H ∩ B).card)) := by
      have le : (H ∩ B).card ≤ 3 := hH ▸ Finset.card_le_card Finset.inter_subset_left
      simp only [h, Finset.inter_comm B H]
      omega
    have rs : (R.map h).sum + (if H ∈ N then g else 0) = a := hRs H hH
    rw [vv, Tsum, hBv]
    omega
  refine ⟨?_, ?_⟩
  · intro H d hH j
    have m := main H d hH
    convert m using 6
    all_goals first
      | (ext; simp)
      | (show _ = (H ∩ B).card; simp only [j]; congr 2; ext; simp)
      | (show _ = (H ∩ B).card; unfold j; congr 1; ext; simp)

  have sub3 : ∀ H : Finset (Fin K), H.card = 3 → ((H ∩ B).card = 3 ↔ H ⊆ B) := by
    intro H hH
    constructor
    · intro h
      have : H ∩ B = H := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      rw [← this]
      exact Finset.inter_subset_right
    · intro h
      rw [Finset.inter_eq_left.mpr h, hH]
  constructor
  · intro all H hHN hsub
    have h3 := hN H hHN
    have m := (main H _ h3).mp (all H h3)
    have j3 := (sub3 H h3).mpr hsub
    have ga := hga ⟨H, hHN⟩
    rw [if_pos hHN, j3] at m
    omega
  · intro no H h3
    apply (main H _ h3).mpr
    have le : (H ∩ B).card ≤ 3 := h3 ▸ Finset.card_le_card Finset.inter_subset_left
    by_cases hHN : H ∈ N
    · have j3 : (H ∩ B).card ≠ 3 := fun e => no H hHN ((sub3 H h3).mp e)
      have ga := hga ⟨H, hHN⟩
      rw [if_pos hHN]
      omega
    · rw [if_neg hHN]
      omega

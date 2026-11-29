import Mathlib.Tactic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1880_aux

open PEqualNP.CircuitLowerBounds

-- =====================================================================
-- Section 1: Pure Nat Arithmetic Bounds (Exponential & Elementary Sym)
-- =====================================================================

private lemma two_mul_pred_pow_lt (r : ℕ) (hr : 1 ≤ r) : 2 * (r - 1) ^ r < r ^ r := by
  match r with
  | 0 => omega
  | 1 => decide
  | t + 2 =>
    have hsub : t + 2 - 1 = t + 1 := by omega
    rw [hsub]
    have hexp : (t + 2) ^ (t + 2) = (1 + (t + 1)) ^ (t + 2) := by ring
    conv_rhs => rw [hexp, add_pow]
    simp only [Nat.cast_id]
    have h01 : ({0, 1} : Finset ℕ) ⊆ Finset.range (t + 3) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_range]
      rcases hx with rfl | rfl <;> omega
    have hsum := Finset.sum_le_sum_of_subset (f := fun j => 1 ^ j * (t + 1) ^ (t + 2 - j) * (t + 2).choose j) h01
    rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)] at hsum
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, mul_one,
      pow_one, Nat.choose_one_right] at hsum
    have hsub1 : t + 2 - 1 = t + 1 := by omega
    rw [hsub1] at hsum
    have hpow : (t + 1) ^ (t + 2) = (t + 1) * (t + 1) ^ (t + 1) := by rw [pow_succ]; ring
    have hpos : 0 < (t + 1) ^ (t + 1) := by positivity
    have hlt_left : 2 * (t + 1) ^ (t + 2) < (t + 1) ^ (t + 2) + (t + 1) ^ (t + 1) * (t + 2) := by
      nlinarith
    exact lt_of_lt_of_le hlt_left hsum

private lemma two_mul_pred_pow_lt_of_le (r q : ℕ) (hr : 1 ≤ r) (hrq : r ≤ q) :
    2 * (r - 1) ^ q < r ^ q := by
  by_cases hr1 : r = 1
  · subst hr1
    simp only [Nat.sub_self, one_pow]
    have hq : 0 < q := by omega
    rw [zero_pow (by omega : q ≠ 0)]
    omega
  · have hlt := two_mul_pred_pow_lt r hr
    have hsplit1 : (r - 1) ^ q = (r - 1) ^ r * (r - 1) ^ (q - r) := by
      rw [← pow_add, Nat.add_sub_cancel' hrq]
    have hsplit2 : r ^ q = r ^ r * r ^ (q - r) := by
      rw [← pow_add, Nat.add_sub_cancel' hrq]
    have hpos : 0 < (r - 1) ^ (q - r) := Nat.pow_pos (by omega)
    have hle : (r - 1) ^ (q - r) ≤ r ^ (q - r) := Nat.pow_le_pow_left (by omega) _
    calc 2 * (r - 1) ^ q
        = (2 * (r - 1) ^ r) * (r - 1) ^ (q - r) := by rw [hsplit1]; ring
      _ < r ^ r * (r - 1) ^ (q - r) := Nat.mul_lt_mul_of_pos_right hlt hpos
      _ ≤ r ^ r * r ^ (q - r) := Nat.mul_le_mul_left _ hle
      _ = r ^ q := hsplit2.symm

private lemma pow2_mul_sub_pow_le (q : ℕ) (hq : 1 ≤ q) :
    ∀ d : ℕ, d ≤ q → 2 ^ d * (q - d) ^ q ≤ q ^ q
  | 0, _ => by simp
  | d + 1, hd => by
    have ih := pow2_mul_sub_pow_le q hq d (by omega)
    have hr := two_mul_pred_pow_lt_of_le (q - d) q (by omega) (by omega)
    have hsub : q - d - 1 = q - (d + 1) := by omega
    rw [hsub] at hr
    calc 2 ^ (d + 1) * (q - (d + 1)) ^ q
        = 2 ^ d * (2 * (q - (d + 1)) ^ q) := by rw [pow_succ]; ring
      _ ≤ 2 ^ d * (q - d) ^ q := Nat.mul_le_mul_left _ (le_of_lt hr)
      _ ≤ q ^ q := ih

private lemma pow2_mul_sub_pow_lt (q d : ℕ) (hq : 1 ≤ q) (hd1 : 1 ≤ d) (hdq : d ≤ q) :
    2 ^ d * (q - d) ^ q < q ^ q := by
  have ih := pow2_mul_sub_pow_le q hq (d - 1) (by omega)
  have hr := two_mul_pred_pow_lt_of_le (q - (d - 1)) q (by omega) (by omega)
  have hsub : q - (d - 1) - 1 = q - d := by omega
  rw [hsub] at hr
  have hp2 : 2 ^ d = 2 ^ (d - 1) * 2 := by rw [← pow_succ]; congr 1; omega
  calc 2 ^ d * (q - d) ^ q
      = 2 ^ (d - 1) * (2 * (q - d) ^ q) := by rw [hp2]; ring
    _ < 2 ^ (d - 1) * (q - (d - 1)) ^ q := Nat.mul_lt_mul_of_pos_left hr (by positivity)
    _ ≤ q ^ q := ih

private lemma pow2_mul_sub_pow_k_lt (q d k B : ℕ) (hq : 1 ≤ q) (hdq : d ≤ q)
    (hB : q * B < k * d) : 2 ^ B * (q - d) ^ k < q ^ k := by
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have : k = 0 := by omega
    subst this; simp at hB
  have hd1 : 1 ≤ d := by
    by_contra hd0
    have : d = 0 := by omega
    subst this; simp at hB
  have h1 := pow2_mul_sub_pow_lt q d hq hd1 hdq
  have h2 : (2 ^ d * (q - d) ^ q) ^ k < (q ^ q) ^ k :=
    Nat.pow_lt_pow_left h1 (by omega)
  have h3 : (2 ^ B * (q - d) ^ k) ^ q < (q ^ k) ^ q := by
    calc (2 ^ B * (q - d) ^ k) ^ q
        = 2 ^ (B * q) * (q - d) ^ (k * q) := by rw [mul_pow, ← pow_mul, ← pow_mul]
      _ ≤ 2 ^ (d * k) * (q - d) ^ (q * k) := by
          rw [mul_comm q k]
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by nlinarith))
      _ = (2 ^ d * (q - d) ^ q) ^ k := by rw [mul_pow, ← pow_mul, ← pow_mul]
      _ < (q ^ q) ^ k := h2
      _ = (q ^ k) ^ q := by rw [← pow_mul, ← pow_mul, mul_comm]
  exact lt_of_pow_lt_pow_left₀ q (Nat.zero_le _) h3

private lemma descFact_mul_pow_le (a E : ℕ) (haE : a ≤ E) :
    ∀ t : ℕ, a.descFactorial t * E ^ t ≤ E.descFactorial t * a ^ t
  | 0 => by simp
  | t + 1 => by
    have ih := descFact_mul_pow_le a E haE t
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    have hstep : (a - t) * E ≤ (E - t) * a := by
      by_cases hat : a ≤ t
      · have : a - t = 0 := Nat.sub_eq_zero_of_le hat
        rw [this, zero_mul]; exact Nat.zero_le _
      · have hta : t ≤ a := by omega
        have hte : t ≤ E := by omega
        have h1 : (a - t) * E + t * E = a * E := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hta]
        have h2 : (E - t) * a + t * a = E * a := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hte]
        have h3 : t * a ≤ t * E := Nat.mul_le_mul_left t haE
        nlinarith
    calc (a - t) * a.descFactorial t * (E ^ t * E)
        = (a.descFactorial t * E ^ t) * ((a - t) * E) := by ring
      _ ≤ (E.descFactorial t * a ^ t) * ((E - t) * a) := Nat.mul_le_mul ih hstep
      _ = (E - t) * E.descFactorial t * (a ^ t * a) := by ring

private lemma choose_mul_pow_le (a E k : ℕ) (haE : a ≤ E) :
    a.choose k * E ^ k ≤ E.choose k * a ^ k := by
  have h1 := descFact_mul_pow_le a E haE k
  have ha : a.descFactorial k = k.factorial * a.choose k := Nat.descFactorial_eq_factorial_mul_choose a k
  have hE : E.descFactorial k = k.factorial * E.choose k := Nat.descFactorial_eq_factorial_mul_choose E k
  rw [ha, hE] at h1
  have h2 : k.factorial * (a.choose k * E ^ k) ≤ k.factorial * (E.choose k * a ^ k) := by
    calc k.factorial * (a.choose k * E ^ k)
        = k.factorial * a.choose k * E ^ k := by ring
      _ ≤ k.factorial * E.choose k * a ^ k := h1
      _ = k.factorial * (E.choose k * a ^ k) := by ring
  exact Nat.le_of_mul_le_mul_left h2 (Nat.factorial_pos k)

private lemma descFactorial_mul_sub (E a : ℕ) :
    ∀ b : ℕ, E.descFactorial a * (E - a).descFactorial b = E.descFactorial (a + b)
  | 0 => by simp
  | b + 1 => by
    have ih := descFactorial_mul_sub E a b
    have hadd : a + (b + 1) = (a + b) + 1 := by omega
    rw [hadd, Nat.descFactorial_succ, Nat.descFactorial_succ]
    have hsub : E - a - b = E - (a + b) := by omega
    rw [hsub]
    calc E.descFactorial a * ((E - (a + b)) * (E - a).descFactorial b)
        = (E - (a + b)) * (E.descFactorial a * (E - a).descFactorial b) := by ring
      _ = (E - (a + b)) * E.descFactorial (a + b) := by rw [ih]

private lemma choose_sub_desc_id (a E k t : ℕ) (htk : t ≤ k) (hkE : k ≤ E) :
    a.choose t * (E - t).choose (k - t) * E.descFactorial t =
      E.choose k * k.choose t * a.descFactorial t := by
  have hstep1 : (E - t).choose (k - t) * E.descFactorial t = E.choose k * k.choose t * t.factorial := by
    have hmul : (k - t).factorial * ((E - t).choose (k - t) * E.descFactorial t) =
        (k - t).factorial * (E.choose k * k.choose t * t.factorial) := by
      have hd1 : (k - t).factorial * (E - t).choose (k - t) = (E - t).descFactorial (k - t) :=
        (Nat.descFactorial_eq_factorial_mul_choose (E - t) (k - t)).symm
      have hd2 : E.descFactorial t * (E - t).descFactorial (k - t) = E.descFactorial k := by
        have := descFactorial_mul_sub E t (k - t)
        rwa [Nat.add_sub_cancel' htk] at this
      have hd3 : E.descFactorial k = k.factorial * E.choose k :=
        Nat.descFactorial_eq_factorial_mul_choose E k
      have hd4 : k.choose t * t.factorial * (k - t).factorial = k.factorial := by
        have := Nat.choose_mul_factorial_mul_factorial htk
        linarith
      calc (k - t).factorial * ((E - t).choose (k - t) * E.descFactorial t)
          = E.descFactorial t * ((k - t).factorial * (E - t).choose (k - t)) := by ring
        _ = E.descFactorial t * (E - t).descFactorial (k - t) := by rw [hd1]
        _ = E.descFactorial k := hd2
        _ = k.factorial * E.choose k := hd3
        _ = (k.choose t * t.factorial * (k - t).factorial) * E.choose k := by rw [hd4]
        _ = (k - t).factorial * (E.choose k * k.choose t * t.factorial) := by ring
    exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos (k - t)) hmul
  calc a.choose t * (E - t).choose (k - t) * E.descFactorial t
      = a.choose t * ((E - t).choose (k - t) * E.descFactorial t) := by ring
    _ = a.choose t * (E.choose k * k.choose t * t.factorial) := by rw [hstep1]
    _ = E.choose k * k.choose t * (t.factorial * a.choose t) := by ring
    _ = E.choose k * k.choose t * a.descFactorial t := by rw [Nat.descFactorial_eq_factorial_mul_choose]

private lemma hypergeom_term_le (a E k t : ℕ) (haE : a ≤ E) (htk : t ≤ k) (hkE : k ≤ E) :
    a.choose t * (E - t).choose (k - t) * E ^ k ≤
      E.choose k * k.choose t * a ^ t * E ^ (k - t) := by
  have hpos : 0 < E.descFactorial t := by
    rw [Nat.descFactorial_pos]; omega
  have hpow : E ^ k = E ^ t * E ^ (k - t) := by
    rw [← pow_add, Nat.add_sub_cancel' htk]
  have hid := choose_sub_desc_id a E k t htk hkE
  have hdesc := descFact_mul_pow_le a E haE t
  have hmul : (a.choose t * (E - t).choose (k - t) * E ^ k) * E.descFactorial t ≤
      (E.choose k * k.choose t * a ^ t * E ^ (k - t)) * E.descFactorial t := by
    calc (a.choose t * (E - t).choose (k - t) * E ^ k) * E.descFactorial t
        = (a.choose t * (E - t).choose (k - t) * E.descFactorial t) * E ^ t * E ^ (k - t) := by
            rw [hpow]; ring
      _ = (E.choose k * k.choose t * a.descFactorial t) * E ^ t * E ^ (k - t) := by rw [hid]
      _ = E.choose k * k.choose t * (a.descFactorial t * E ^ t) * E ^ (k - t) := by ring
      _ ≤ E.choose k * k.choose t * (E.descFactorial t * a ^ t) * E ^ (k - t) := by
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hdesc)
      _ = (E.choose k * k.choose t * a ^ t * E ^ (k - t)) * E.descFactorial t := by ring
  exact Nat.le_of_mul_le_mul_right hmul hpos

private def elemSym {α : Type*} [DecidableEq α] (s : Finset α) (k : ℕ) (f : α → ℕ) : ℕ :=
  (s.powersetCard k).sum (fun H => H.prod f)

private lemma elemSym_swap_zero_two {α : Type*} [DecidableEq α] (s : Finset α) (k : ℕ)
    (f : α → ℕ) (x y : α) (hx : x ∈ s) (hy : y ∈ s) (hfx : f x = 0) (hfy : f y = 2) :
    elemSym s k f ≤ elemSym s k (Function.update (Function.update f x 1) y 1) := by
  have hxy : x ≠ y := by intro h; subst h; omega
  set g := Function.update (Function.update f x 1) y 1
  have hgx : g x = 1 := by simp [g, hxy]
  have hgy : g y = 1 := by simp [g]
  have hgo : ∀ z, z ≠ x → z ≠ y → g z = f z := by
    intro z hzx hzy; simp [g, hzx, hzy]
  let P := s.powersetCard k
  let P00 := P.filter (fun H => x ∉ H ∧ y ∉ H)
  let P11 := P.filter (fun H => x ∈ H ∧ y ∈ H)
  let P10 := P.filter (fun H => x ∈ H ∧ y ∉ H)
  let P01 := P.filter (fun H => x ∉ H ∧ y ∈ H)
  have hsplit : ∀ h : α → ℕ, elemSym s k h =
      P00.sum (fun H => H.prod h) + P11.sum (fun H => H.prod h) +
      P10.sum (fun H => H.prod h) + P01.sum (fun H => H.prod h) := by
    intro h
    dsimp only [elemSym]
    have h1 := (Finset.sum_filter_add_sum_filter_not P (fun H => x ∈ H) (fun H => H.prod h)).symm
    have h2 := (Finset.sum_filter_add_sum_filter_not (P.filter (fun H => x ∈ H)) (fun H => y ∈ H) (fun H => H.prod h)).symm
    have h3 := (Finset.sum_filter_add_sum_filter_not (P.filter (fun H => x ∉ H)) (fun H => y ∈ H) (fun H => H.prod h)).symm
    simp only [Finset.filter_filter] at h2 h3
    rw [h1, h2, h3]
    have hP00 : P.filter (fun H => x ∉ H ∧ y ∉ H) = P00 := rfl
    have hP11 : P.filter (fun H => x ∈ H ∧ y ∈ H) = P11 := rfl
    have hP10 : P.filter (fun H => x ∈ H ∧ y ∉ H) = P10 := rfl
    have hP01 : P.filter (fun H => x ∉ H ∧ y ∈ H) = P01 := rfl
    rw [hP00, hP11, hP10, hP01]; ring
  rw [hsplit f, hsplit g]
  have h00 : P00.sum (fun H => H.prod f) = P00.sum (fun H => H.prod g) := by
    refine Finset.sum_congr rfl fun H hH => Finset.prod_congr rfl fun z hz => ?_
    have hm := (Finset.mem_filter.mp hH).2
    exact (hgo z (fun h => hm.1 (h ▸ hz)) (fun h => hm.2 (h ▸ hz))).symm
  have h11 : P11.sum (fun H => H.prod f) ≤ P11.sum (fun H => H.prod g) := by
    refine Finset.sum_le_sum fun H hH => ?_
    have hm := (Finset.mem_filter.mp hH).2
    have hzero : H.prod f = 0 := Finset.prod_eq_zero hm.1 hfx
    rw [hzero]; exact Nat.zero_le _
  have hpair : P10.sum (fun H => H.prod f) + P01.sum (fun H => H.prod f) =
      P10.sum (fun H => H.prod g) + P01.sum (fun H => H.prod g) := by
    have hbij : ∀ h : α → ℕ, P01.sum (fun H => H.prod h) =
        P10.sum (fun H => (insert y (H.erase x)).prod h) := by
      intro h
      refine Finset.sum_nbij (fun H => insert x (H.erase y)) ?_ ?_ ?_ ?_
      · intro H hH
        rw [Finset.mem_filter] at hH ⊢
        obtain ⟨hP, hnx, hyH⟩ := hH
        rw [Finset.mem_powersetCard] at hP ⊢
        refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self x _, ?_⟩
        · intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hx
          · exact hP.1 (Finset.mem_of_mem_erase hz')
        · rw [Finset.card_insert_of_notMem (fun hm => hnx (Finset.mem_of_mem_erase hm)),
            Finset.card_erase_of_mem hyH]
          have hpos : 1 ≤ H.card := Finset.card_pos.mpr ⟨y, hyH⟩
          omega
        · intro hm
          rcases Finset.mem_insert.mp hm with h1 | h2
          · exact hxy h1.symm
          · exact (Finset.mem_erase.mp h2).1 rfl
      · intro H1 h1 H2 h2 heq
        have hm1 := (Finset.mem_filter.mp h1).2
        have hm2 := (Finset.mem_filter.mp h2).2
        ext z
        by_cases hzx : z = x
        · subst hzx; simp [hm1.1, hm2.1]
        · by_cases hzy : z = y
          · subst hzy; simp [hm1.2, hm2.2]
          · have hiff := congrArg (fun S => z ∈ S) heq
            simp only [Finset.mem_insert, Finset.mem_erase, hzx, hzy, false_or, ne_eq,
              not_false_eq_true, true_and] at hiff
            exact Iff.of_eq hiff
      · intro H hH
        change H ∈ P10 at hH
        dsimp only [P10] at hH
        rw [Finset.mem_filter] at hH
        obtain ⟨hP, hxH, hny⟩ := hH
        refine ⟨insert y (H.erase x), ?_, ?_⟩
        · change insert y (H.erase x) ∈ P01
          dsimp only [P01]
          rw [Finset.mem_filter]
          rw [Finset.mem_powersetCard] at hP ⊢
          refine ⟨⟨?_, ?_⟩, ?_, Finset.mem_insert_self y _⟩
          · intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact hy
            · exact hP.1 (Finset.mem_of_mem_erase hz')
          · rw [Finset.card_insert_of_notMem (fun hm => hny (Finset.mem_of_mem_erase hm)),
              Finset.card_erase_of_mem hxH]
            have hpos : 1 ≤ H.card := Finset.card_pos.mpr ⟨x, hxH⟩
            omega
          · intro hm
            rcases Finset.mem_insert.mp hm with h1 | h2
            · exact hxy h1
            · exact (Finset.mem_erase.mp h2).1 rfl
        · ext z
          simp only [Finset.mem_insert, Finset.mem_erase]
          by_cases hzx : z = x
          · subst hzx; simp [hxH]
          · by_cases hzy : z = y
            · subst hzy; simp [hny, hxy.symm]
            · simp [hzx, hzy]
      · intro H hH
        have hm := (Finset.mem_filter.mp hH).2
        have hback : insert y ((insert x (H.erase y)).erase x) = H := by
          ext z
          simp only [Finset.mem_insert, Finset.mem_erase]
          by_cases hzy : z = y
          · subst hzy; simp [hm.2]
          · by_cases hzx : z = x
            · subst hzx; simp [hm.1, hxy]
            · simp [hzx, hzy]
        rw [hback]
    rw [hbij f, hbij g, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun H hH => ?_
    have hm := (Finset.mem_filter.mp hH).2
    have hnx : x ∉ H.erase x := Finset.notMem_erase x H
    have hny : y ∉ H.erase x := fun h => hm.2 (Finset.mem_of_mem_erase h)
    have hrest : (H.erase x).prod g = (H.erase x).prod f := by
      refine Finset.prod_congr rfl fun z hz => ?_
      exact hgo z (Finset.mem_erase.mp hz).1 (fun h => hny (h ▸ hz))
    have hf1 : H.prod f = 0 := Finset.prod_eq_zero hm.1 hfx
    have hf2 : (insert y (H.erase x)).prod f = 2 * (H.erase x).prod f := by
      rw [Finset.prod_insert hny, hfy]
    have hg1 : H.prod g = (H.erase x).prod f := by
      have h1 : H.prod g = g x * (H.erase x).prod g := by
        conv_lhs => rw [← Finset.insert_erase hm.1]
        exact Finset.prod_insert hnx
      rw [h1, hgx, one_mul, hrest]
    have hg2 : (insert y (H.erase x)).prod g = (H.erase x).prod f := by
      have h2 : (insert y (H.erase x)).prod g = g y * (H.erase x).prod g := Finset.prod_insert hny
      rw [h2, hgy, one_mul, hrest]
    rw [hf1, hf2, hg1, hg2]; ring
  omega

private lemma elemSym_bound_le_one {α : Type*} [DecidableEq α] (s : Finset α) (k : ℕ)
    (f : α → ℕ) (hf : ∀ x ∈ s, f x ≤ 1) :
    elemSym s k f * s.card ^ k ≤ s.card.choose k * (s.sum f) ^ k := by
  let A := s.filter (fun x => f x = 1)
  have hsum : s.sum f = A.card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x hx => ?_
    have := hf x hx
    by_cases h1 : f x = 1 <;> simp [h1] <;> omega
  have helem : elemSym s k f = A.card.choose k := by
    dsimp only [elemSym]
    have hcard : (A.powersetCard k).card = A.card.choose k := Finset.card_powersetCard k A
    rw [← hcard, Finset.card_eq_sum_ones]
    have hsub : A.powersetCard k ⊆ s.powersetCard k :=
      Finset.powersetCard_mono (Finset.filter_subset _ s)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun H hH => ?_
      have hHA : H ⊆ A := (Finset.mem_powersetCard.mp hH).1
      exact Finset.prod_eq_one fun x hx => (Finset.mem_filter.mp (hHA hx)).2
    · intro H hHs hHnA
      have hHs' := (Finset.mem_powersetCard.mp hHs).1
      have hcardH := (Finset.mem_powersetCard.mp hHs).2
      have hnot : ¬H ⊆ A := fun h => hHnA (Finset.mem_powersetCard.mpr ⟨h, hcardH⟩)
      rw [Finset.not_subset] at hnot
      obtain ⟨x, hxH, hxA⟩ := hnot
      have hx0 : f x = 0 := by
        have hxs := hHs' hxH
        have := hf x hxs
        have hne : f x ≠ 1 := fun h1 => hxA (Finset.mem_filter.mpr ⟨hxs, h1⟩)
        omega
      exact Finset.prod_eq_zero hxH hx0
  rw [hsum, helem]
  exact choose_mul_pow_le A.card s.card k (Finset.card_le_card (Finset.filter_subset _ s))

private lemma elemSym_bound_one_two {α : Type*} [DecidableEq α] (s : Finset α) (k : ℕ)
    (hk : k ≤ s.card) (f : α → ℕ) (hf : ∀ x ∈ s, 1 ≤ f x ∧ f x ≤ 2) :
    elemSym s k f * s.card ^ k ≤ s.card.choose k * (s.sum f) ^ k := by
  let T := s.filter (fun x => f x = 2)
  have hTs : T ⊆ s := Finset.filter_subset _ s
  have hTa : T.card ≤ s.card := Finset.card_le_card hTs
  have hsum : s.sum f = T.card + s.card := by
    have hfx : ∀ x ∈ s, f x = (if f x = 2 then 1 else 0) + 1 := by
      intro x hx
      have := hf x hx
      by_cases h2 : f x = 2 <;> simp [h2] <;> omega
    calc s.sum f = s.sum (fun x => (if f x = 2 then 1 else 0) + 1) := Finset.sum_congr rfl hfx
      _ = s.sum (fun x => if f x = 2 then 1 else 0) + s.sum (fun _ => 1) := Finset.sum_add_distrib
      _ = T.card + s.card := by simp [T, Finset.sum_filter]
  have helem : elemSym s k f =
      ∑ t ∈ Finset.range (k + 1), T.card.choose t * (s.card - t).choose (k - t) := by
    dsimp only [elemSym]
    have hprod : ∀ H ∈ s.powersetCard k, H.prod f = ((H ∩ T).powerset).card := by
      intro H hH
      have hHs := (Finset.mem_powersetCard.mp hH).1
      rw [Finset.card_powerset]
      have hfx : ∀ x ∈ H, f x = if x ∈ H ∩ T then 2 else 1 := by
        intro x hx
        have hxs := hHs hx
        have := hf x hxs
        by_cases h2 : f x = 2
        · have hxT : x ∈ H ∩ T := Finset.mem_inter.mpr ⟨hx, Finset.mem_filter.mpr ⟨hxs, h2⟩⟩
          simp [hxT, h2]
        · have hxT : x ∉ H ∩ T := fun hm => h2 (Finset.mem_filter.mp (Finset.mem_inter.mp hm).2).2
          simp [hxT]; omega
      calc H.prod f = H.prod (fun x => if x ∈ H ∩ T then 2 else 1) := Finset.prod_congr rfl hfx
        _ = (H.filter (fun x => x ∈ H ∩ T)).prod (fun _ => 2) := by
              rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
        _ = (H ∩ T).prod (fun _ => 2) := by
              congr 1; ext x; simp
        _ = 2 ^ (H ∩ T).card := by simp
    rw [Finset.sum_congr rfl hprod]
    have hswap : (s.powersetCard k).sum (fun H => ((H ∩ T).powerset).card) =
        T.powerset.sum (fun R => ((s.powersetCard k).filter (fun H => R ⊆ H)).card) := by
      have h1 : ∀ H ∈ s.powersetCard k, ((H ∩ T).powerset).card =
          T.powerset.sum (fun R => if R ⊆ H then 1 else 0) := by
        intro H _
        rw [Finset.card_eq_sum_ones]
        have hsub : (H ∩ T).powerset ⊆ T.powerset := Finset.powerset_mono.mpr Finset.inter_subset_right
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun R hR => ?_
          have hRH : R ⊆ H := Finset.Subset.trans (Finset.mem_powerset.mp hR) Finset.inter_subset_left
          simp [hRH]
        · intro R hRT hRnot
          have hnot : ¬R ⊆ H := fun hRH =>
            hRnot (Finset.mem_powerset.mpr (Finset.subset_inter hRH (Finset.mem_powerset.mp hRT)))
          simp [hnot]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun R _ => ?_
      simp [Finset.sum_filter]
    rw [hswap]
    have hRcard : ∀ R ∈ T.powerset, ((s.powersetCard k).filter (fun H => R ⊆ H)).card =
        if R.card ≤ k then (s.card - R.card).choose (k - R.card) else 0 := by
      intro R hR
      have hRs : R ⊆ s := Finset.Subset.trans (Finset.mem_powerset.mp hR) hTs
      by_cases hRk : R.card ≤ k
      · rw [if_pos hRk]
        have hbij : ((s.powersetCard k).filter (fun H => R ⊆ H)).card =
            ((s \ R).powersetCard (k - R.card)).card := by
          refine Finset.card_bij (fun H _ => H \ R) ?_ ?_ ?_
          · intro H hH
            rw [Finset.mem_filter, Finset.mem_powersetCard] at hH
            rw [Finset.mem_powersetCard]
            exact ⟨Finset.sdiff_subset_sdiff hH.1.1 (Finset.Subset.refl R),
              by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hH.2, hH.1.2]⟩
          · intro H1 h1 H2 h2 heq
            have hR1 := (Finset.mem_filter.mp h1).2
            have hR2 := (Finset.mem_filter.mp h2).2
            rw [← Finset.sdiff_union_of_subset hR1, ← Finset.sdiff_union_of_subset hR2, heq]
          · intro U hU
            rw [Finset.mem_powersetCard] at hU
            have hdisj : Disjoint U R := Finset.disjoint_of_subset_left hU.1 Finset.sdiff_disjoint
            refine ⟨U ∪ R, ?_, Finset.union_sdiff_cancel_right hdisj⟩
            rw [Finset.mem_filter, Finset.mem_powersetCard]
            refine ⟨⟨Finset.union_subset (Finset.Subset.trans hU.1 Finset.sdiff_subset) hRs, ?_⟩,
              Finset.subset_union_right⟩
            rw [Finset.card_union_of_disjoint hdisj, hU.2, Nat.sub_add_cancel hRk]
        rw [hbij, Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_eq_left.mpr hRs]
      · rw [if_neg hRk, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro H hH hRH
        have := Finset.card_le_card hRH
        rw [(Finset.mem_powersetCard.mp hH).2] at this
        omega
    rw [Finset.sum_congr rfl hRcard]
    have hgroup : T.powerset.sum (fun R => if R.card ≤ k then (s.card - R.card).choose (k - R.card) else 0) =
        ∑ t ∈ Finset.range (k + 1),
          (T.powerset.filter (fun R => R.card = t)).sum (fun _ => (s.card - t).choose (k - t)) := by
      have h1 := Finset.sum_fiberwise_of_maps_to (s := T.powerset.filter (fun R => R.card ≤ k))
        (t := Finset.range (k + 1)) (g := Finset.card)
        (f := fun R => (s.card - R.card).choose (k - R.card))
        (fun R hR => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hR).2))
      rw [← Finset.sum_filter, ← h1]
      refine Finset.sum_congr rfl fun t ht => ?_
      have htk : t ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      have hfeq : (T.powerset.filter (fun R => R.card ≤ k)).filter (fun R => R.card = t) =
          T.powerset.filter (fun R => R.card = t) := by
        ext R; simp only [Finset.mem_filter]; constructor
        · intro h; exact ⟨h.1.1, h.2⟩
        · intro h; exact ⟨⟨h.1, h.2 ▸ htk⟩, h.2⟩
      rw [hfeq]
      refine Finset.sum_congr rfl fun R hR => ?_
      rw [(Finset.mem_filter.mp hR).2]
    rw [hgroup]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_const, smul_eq_mul]
    congr 1
    have hpc : T.powerset.filter (fun R => R.card = t) = T.powersetCard t := by
      ext R; simp [Finset.mem_powersetCard, Finset.mem_powerset]
    rw [hpc, Finset.card_powersetCard]
  rw [helem, hsum, Finset.sum_mul]
  calc ∑ t ∈ Finset.range (k + 1), T.card.choose t * (s.card - t).choose (k - t) * s.card ^ k
      ≤ ∑ t ∈ Finset.range (k + 1), s.card.choose k * k.choose t * T.card ^ t * s.card ^ (k - t) := by
        refine Finset.sum_le_sum fun t ht =>
          hypergeom_term_le T.card s.card k t hTa (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)) hk
    _ = s.card.choose k * ∑ t ∈ Finset.range (k + 1), T.card ^ t * s.card ^ (k - t) * k.choose t := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => by ring
    _ = s.card.choose k * (T.card + s.card) ^ k := by rw [add_pow]; simp only [Nat.cast_id]

private lemma elemSym_bound_two {α : Type*} [DecidableEq α] (s : Finset α) (k : ℕ)
    (hk : k ≤ s.card) :
    ∀ (m : ℕ) (f : α → ℕ), (∀ x ∈ s, f x ≤ 2) → (s.filter (fun x => f x = 2)).card = m →
      elemSym s k f * s.card ^ k ≤ s.card.choose k * (s.sum f) ^ k := by
  intro m
  induction m with
  | zero =>
    intro f hf h0
    have hle1 : ∀ x ∈ s, f x ≤ 1 := by
      intro x hx
      have hne2 : f x ≠ 2 := by
        intro h2
        have hmem : x ∈ s.filter (fun z => f z = 2) := Finset.mem_filter.mpr ⟨hx, h2⟩
        have hpos := Finset.card_pos.mpr ⟨x, hmem⟩
        omega
      have := hf x hx; omega
    exact elemSym_bound_le_one s k f hle1
  | succ m ih =>
    intro f hf hm
    by_cases h0 : ∃ x ∈ s, f x = 0
    · obtain ⟨x, hx, hfx⟩ := h0
      have h2pos : (s.filter (fun z => f z = 2)).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨y, hyF⟩ := h2pos
      obtain ⟨hy, hfy⟩ := Finset.mem_filter.mp hyF
      have hxy : x ≠ y := by intro h; subst h; omega
      set g := Function.update (Function.update f x 1) y 1
      have hg_le : ∀ z ∈ s, g z ≤ 2 := by
        intro z hz
        by_cases hzy : z = y
        · subst hzy; simp [g]
        · by_cases hzx : z = x
          · subst hzx; simp [g, hxy]
          · simp [g, hzy, hzx]; exact hf z hz
      have hg_sum : s.sum g = s.sum f := by
        have h1 : ∀ z ∈ s, g z = (if z = y then 1 else if z = x then 1 else f z) := by
          intro z _
          by_cases hzy : z = y
          · subst hzy; simp [g]
          · by_cases hzx : z = x
            · subst hzx; simp [g, hxy]
            · simp [g, hzy, hzx]
        rw [Finset.sum_congr rfl h1]
        have hxne : x ∈ s.erase y := Finset.mem_erase.mpr ⟨hxy, hx⟩
        rw [← Finset.add_sum_erase s _ hy, ← Finset.add_sum_erase s f hy]
        rw [← Finset.add_sum_erase (s.erase y) _ hxne, ← Finset.add_sum_erase (s.erase y) f hxne]
        rw [if_pos rfl, if_neg hxy, if_pos rfl, hfx, hfy]
        have hrest : ((s.erase y).erase x).sum (fun z => if z = y then 1 else if z = x then 1 else f z) =
            ((s.erase y).erase x).sum f := by
          refine Finset.sum_congr rfl fun z hz => ?_
          have hzx : z ≠ x := (Finset.mem_erase.mp hz).1
          have hzy : z ≠ y := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
          simp [hzy, hzx]
        rw [hrest]
        ring
      have hg_card : (s.filter (fun z => g z = 2)).card = m := by
        have hfeq : s.filter (fun z => g z = 2) = (s.filter (fun z => f z = 2)).erase y := by
          ext z
          simp only [Finset.mem_filter, Finset.mem_erase]
          by_cases hzy : z = y
          · subst hzy; simp [g]
          · by_cases hzx : z = x
            · subst hzx; simp [g, hxy, hfx]
            · simp [g, hzy, hzx]
        rw [hfeq, Finset.card_erase_of_mem hyF, hm]; omega
      have hstep := elemSym_swap_zero_two s k f x y hx hy hfx hfy
      calc elemSym s k f * s.card ^ k
          ≤ elemSym s k g * s.card ^ k := Nat.mul_le_mul_right _ hstep
        _ ≤ s.card.choose k * (s.sum g) ^ k := ih g hg_le hg_card
        _ = s.card.choose k * (s.sum f) ^ k := by rw [hg_sum]
    · push_neg at h0
      have h12 : ∀ x ∈ s, 1 ≤ f x ∧ f x ≤ 2 := fun x hx =>
        ⟨Nat.pos_of_ne_zero (h0 x hx), hf x hx⟩
      exact elemSym_bound_one_two s k hk f h12

private lemma sum_pow2_shift (E : ℕ) :
    (∑ s ∈ Finset.range E, 2 ^ (E - s)) < 2 ^ (E + 2) := by
  have haux : ∀ m : ℕ, (∑ j ∈ Finset.range m, 2 ^ (j + 1)) + 2 = 2 ^ (m + 1) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hp : 2 ^ (m + 2) = 2 ^ (m + 1) + 2 ^ (m + 1) := by rw [pow_succ]; ring
      omega
  have hrev : (∑ s ∈ Finset.range E, 2 ^ (E - s)) = ∑ j ∈ Finset.range E, 2 ^ (j + 1) := by
    have := Finset.sum_range_reflect (fun j => 2 ^ (j + 1)) E
    rw [← this]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hlt := Finset.mem_range.mp hs
    congr 1; omega
  rw [hrev]
  have h1 := haux E
  have h2 : 2 ^ (E + 1) ≤ 2 ^ (E + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

-- =====================================================================
-- Section 2: OR2 Circuit Semantics (Support & Level Tracking)
-- =====================================================================

private def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

private lemma wiresFrom_append (gs1 gs2 : List Gate) (w : List Bool) :
    wiresFrom (gs1 ++ gs2) w = wiresFrom gs2 (wiresFrom gs1 w) := by
  simp [wiresFrom, List.foldl_append]

private lemma wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have hstep : wiresFrom (g :: gs) w =
        wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [hstep, ht]; simp

private lemma length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

private lemma getD_append_left {α : Type*} (l1 l2 : List α) (i : ℕ) (d : α) (h : i < l1.length) :
    (l1 ++ l2).getD i d = l1.getD i d := by
  simp [List.getD, List.getElem?_append_left h]

private lemma getD_append_right {α : Type*} (l1 l2 : List α) (i : ℕ) (d : α) (h : l1.length ≤ i) :
    (l1 ++ l2).getD i d = l2.getD (i - l1.length) d := by
  simp [List.getD, List.getElem?_append_right h]

private lemma getD_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) (i : ℕ) (d : α) (h : i < n) :
    (List.ofFn f).getD i d = f ⟨i, h⟩ := by
  simp [List.getD, h]

private lemma getD_wiresFrom_lt (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, getD_append_left _ _ _ _ h]

private def OR2Gate (bound : ℕ) (g : Gate) : Prop :=
  g.op = GateOp.or ∧ g.inputs.length = 2 ∧ ∀ u ∈ g.inputs, u < bound

private def OR2Good (m : ℕ) (gs : List Gate) : Prop :=
  ∀ j < gs.length, OR2Gate (m + j) (gs.getD j ⟨GateOp.or, []⟩)

private lemma or2Good_nil (m : ℕ) : OR2Good m [] := by
  intro j hj; simp at hj

private lemma or2Good_single {m u v : ℕ} (hu : u < m) (hv : v < m) :
    OR2Good m [⟨GateOp.or, [u, v]⟩] := by
  intro j hj
  have hj0 : j = 0 := by simp at hj; omega
  subst hj0
  refine ⟨rfl, rfl, fun w hw => ?_⟩
  simp only [List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl <;> omega

private lemma or2Good_append {m : ℕ} {gs1 gs2 : List Gate}
    (h1 : OR2Good m gs1) (h2 : OR2Good (m + gs1.length) gs2) :
    OR2Good m (gs1 ++ gs2) := by
  intro j hj
  by_cases hj1 : j < gs1.length
  · rw [getD_append_left gs1 gs2 j _ hj1]; exact h1 j hj1
  · have hge : gs1.length ≤ j := Nat.le_of_not_lt hj1
    have hj2 : j - gs1.length < gs2.length := by simp at hj; omega
    rw [getD_append_right gs1 gs2 j _ hge]
    have hadd : m + gs1.length + (j - gs1.length) = m + j := by omega
    rw [← hadd]
    exact h2 (j - gs1.length) hj2

private def suppStep {n : ℕ} (s : List (Finset (Fin (2 * n)))) (g : Gate) :
    List (Finset (Fin (2 * n))) :=
  s ++ [g.inputs.foldl (fun acc u => acc ∪ s.getD u ∅) ∅]

private def suppFrom {n : ℕ} (gs : List Gate) (s : List (Finset (Fin (2 * n)))) :
    List (Finset (Fin (2 * n))) :=
  gs.foldl suppStep s

private def initSupp (n : ℕ) : List (Finset (Fin (2 * n))) :=
  List.ofFn (fun l : Fin (2 * n) => ({l} : Finset (Fin (2 * n))))

private lemma suppFrom_append {n : ℕ} (gs1 gs2 : List Gate) (s : List (Finset (Fin (2 * n)))) :
    suppFrom (gs1 ++ gs2) s = suppFrom gs2 (suppFrom gs1 s) := by
  simp [suppFrom, List.foldl_append]

private lemma suppFrom_prefix {n : ℕ} (gs : List Gate) : ∀ s : List (Finset (Fin (2 * n))),
    ∃ t : List (Finset (Fin (2 * n))), suppFrom gs s = s ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro s; exact ⟨[], by simp [suppFrom], rfl⟩
  | cons g gs ih =>
    intro s
    obtain ⟨t, ht, hl⟩ := ih (suppStep s g)
    refine ⟨g.inputs.foldl (fun acc u => acc ∪ s.getD u ∅) ∅ :: t, ?_, by simp [hl]⟩
    have hstep : suppFrom (g :: gs) s = suppFrom gs (suppStep s g) := rfl
    rw [hstep, ht]; simp [suppStep]

private lemma length_suppFrom {n : ℕ} (gs : List Gate) (s : List (Finset (Fin (2 * n)))) :
    (suppFrom gs s).length = s.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := suppFrom_prefix gs s
  rw [ht]; simp [hl]

private lemma getD_suppFrom_lt {n : ℕ} (gs : List Gate) (s : List (Finset (Fin (2 * n)))) (i : ℕ)
    (h : i < s.length) : (suppFrom gs s).getD i ∅ = s.getD i ∅ := by
  obtain ⟨t, ht, _⟩ := suppFrom_prefix gs s
  rw [ht, getD_append_left _ _ _ _ h]

private lemma getD_suppFrom_or2 {n : ℕ} (u v : ℕ) (s : List (Finset (Fin (2 * n)))) :
    (suppFrom [⟨GateOp.or, [u, v]⟩] s).getD s.length ∅ = s.getD u ∅ ∪ s.getD v ∅ := by
  have h : suppFrom [⟨GateOp.or, [u, v]⟩] s = s ++ [∅ ∪ s.getD u ∅ ∪ s.getD v ∅] := rfl
  rw [h, getD_append_right _ _ _ _ (le_refl _)]
  simp

private lemma getD_suppFrom_gate {n : ℕ} : ∀ (gs : List Gate) (s : List (Finset (Fin (2 * n)))),
    OR2Good s.length gs →
    ∀ j < gs.length, ∃ u v, (gs.getD j ⟨GateOp.or, []⟩).inputs = [u, v] ∧
      u < s.length + j ∧ v < s.length + j ∧
      (suppFrom gs s).getD (s.length + j) ∅ =
        (suppFrom gs s).getD u ∅ ∪ (suppFrom gs s).getD v ∅
  | [], _, _, j, hj => by simp at hj
  | g :: gs, s, hgood, j, hj => by
    have hg0 : OR2Gate s.length g := by have := hgood 0 (by simp); simpa using this
    obtain ⟨hop, hilen, hin⟩ := hg0
    obtain ⟨u, v, huv⟩ : ∃ u v, g.inputs = [u, v] := by
      cases h1 : g.inputs with
      | nil => simp [h1] at hilen
      | cons a tl =>
        cases tl with
        | nil => simp [h1] at hilen
        | cons b tl2 =>
          cases tl2 with
          | nil => exact ⟨a, b, rfl⟩
          | cons _ _ => simp [h1] at hilen
    have hu : u < s.length := hin u (by simp [huv])
    have hv : v < s.length := hin v (by simp [huv])
    have hsp : g :: gs = [g] ++ gs := rfl
    rw [hsp, suppFrom_append]
    set s1 := suppFrom [g] s
    have hs1_len : s1.length = s.length + 1 := by rw [length_suppFrom]; simp
    cases j with
    | zero =>
      refine ⟨u, v, by simpa using huv, by omega, by omega, ?_⟩
      rw [add_zero, getD_suppFrom_lt gs s1 s.length (by omega),
        getD_suppFrom_lt gs s1 u (by omega), getD_suppFrom_lt gs s1 v (by omega),
        getD_suppFrom_lt [g] s u hu, getD_suppFrom_lt [g] s v hv]
      have hge : g = ⟨GateOp.or, [u, v]⟩ := by cases g; simp at hop huv; simp [hop, huv]
      dsimp only [s1]; rw [hge, getD_suppFrom_or2]
    | succ k =>
      have hk : k < gs.length := by simp at hj; omega
      have hgood2 : OR2Good s1.length gs := by
        intro j' hj'
        have := hgood (j' + 1) (by simp; omega)
        simp only [List.getD_cons_succ] at this
        have hadd : s.length + (j' + 1) = s1.length + j' := by omega
        rw [← hadd]; exact this
      obtain ⟨u', v', huv', hu', hv', hsup⟩ := getD_suppFrom_gate gs s1 hgood2 k hk
      refine ⟨u', v', ?_, by omega, by omega, ?_⟩
      · simpa using huv'
      · have hadd : s.length + (k + 1) = s1.length + k := by omega
        rw [hadd]; exact hsup

private def levelStep (lv : List ℕ) (g : Gate) : List ℕ :=
  lv ++ [(g.inputs.foldl (fun acc u => max acc (lv.getD u 0)) 0) + 1]

private def levelFrom (gs : List Gate) (lv : List ℕ) : List ℕ :=
  gs.foldl levelStep lv

private def initLevel (n : ℕ) : List ℕ := List.replicate (2 * n) 0

private lemma levelFrom_append (gs1 gs2 : List Gate) (lv : List ℕ) :
    levelFrom (gs1 ++ gs2) lv = levelFrom gs2 (levelFrom gs1 lv) := by
  simp [levelFrom, List.foldl_append]

private lemma levelFrom_prefix (gs : List Gate) : ∀ lv : List ℕ,
    ∃ t : List ℕ, levelFrom gs lv = lv ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro lv; exact ⟨[], by simp [levelFrom], rfl⟩
  | cons g gs ih =>
    intro lv
    obtain ⟨t, ht, hl⟩ := ih (levelStep lv g)
    refine ⟨((g.inputs.foldl (fun acc u => max acc (lv.getD u 0)) 0) + 1) :: t, ?_, by simp [hl]⟩
    have hstep : levelFrom (g :: gs) lv = levelFrom gs (levelStep lv g) := rfl
    rw [hstep, ht]; simp [levelStep]

private lemma length_levelFrom (gs : List Gate) (lv : List ℕ) :
    (levelFrom gs lv).length = lv.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := levelFrom_prefix gs lv
  rw [ht]; simp [hl]

private lemma getD_levelFrom_lt (gs : List Gate) (lv : List ℕ) (i : ℕ) (h : i < lv.length) :
    (levelFrom gs lv).getD i 0 = lv.getD i 0 := by
  obtain ⟨t, ht, _⟩ := levelFrom_prefix gs lv
  rw [ht, getD_append_left _ _ _ _ h]

private lemma getD_levelFrom_or2 (u v : ℕ) (lv : List ℕ) :
    (levelFrom [⟨GateOp.or, [u, v]⟩] lv).getD lv.length 0 = max (lv.getD u 0) (lv.getD v 0) + 1 := by
  have h : levelFrom [⟨GateOp.or, [u, v]⟩] lv = lv ++ [max (max 0 (lv.getD u 0)) (lv.getD v 0) + 1] := rfl
  rw [h, getD_append_right _ _ _ _ (le_refl _)]
  simp

private lemma wiresFrom_unit_eq_supp_aux {n : ℕ} (l : Fin (2 * n)) :
    ∀ (gs : List Gate) (w : List Bool) (s : List (Finset (Fin (2 * n)))),
      w.length = s.length → OR2Good w.length gs →
      (∀ i < w.length, w.getD i false = decide (l ∈ s.getD i ∅)) →
      ∀ i < w.length + gs.length,
        (wiresFrom gs w).getD i false = decide (l ∈ (suppFrom gs s).getD i ∅)
  | [], w, s, _, _, hw, i, hi => by simp only [List.length_nil, add_zero] at hi; exact hw i hi
  | g :: gs, w, s, hlen, hgood, hw, i, hi => by
    have hg0 : OR2Gate w.length g := by
      have := hgood 0 (by simp); simpa using this
    obtain ⟨hop, hilen, hin⟩ := hg0
    obtain ⟨u, v, huv⟩ : ∃ u v, g.inputs = [u, v] := by
      cases h1 : g.inputs with
      | nil => simp [h1] at hilen
      | cons a tl =>
        cases tl with
        | nil => simp [h1] at hilen
        | cons b tl2 =>
          cases tl2 with
          | nil => exact ⟨a, b, rfl⟩
          | cons _ _ => simp [h1] at hilen
    have hu : u < w.length := hin u (by simp [huv])
    have hv : v < w.length := hin v (by simp [huv])
    have hsp : g :: gs = [g] ++ gs := rfl
    rw [hsp, wiresFrom_append, suppFrom_append]
    set w1 := wiresFrom [g] w
    set s1 := suppFrom [g] s
    have hw1_len : w1.length = w.length + 1 := by rw [length_wiresFrom]; simp
    have hs1_len : s1.length = s.length + 1 := by rw [length_suppFrom]; simp
    have hgood2 : OR2Good w1.length gs := by
      intro j hj
      have := hgood (j + 1) (by simp; omega)
      simp only [List.getD_cons_succ] at this
      have hadd : w.length + (j + 1) = w1.length + j := by omega
      rw [← hadd]; exact this
    have hw1 : ∀ k < w1.length, w1.getD k false = decide (l ∈ s1.getD k ∅) := by
      intro k hk
      by_cases hlt : k < w.length
      · rw [getD_wiresFrom_lt [g] w k hlt, getD_suppFrom_lt [g] s k (by omega), hw k hlt]
      · have hkeq : k = w.length := by omega
        subst hkeq
        have hstepw : w1 = w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)] := rfl
        have hsteps : s1 = s ++ [g.inputs.foldl (fun acc x => acc ∪ s.getD x ∅) ∅] := rfl
        rw [hstepw, getD_append_right _ _ _ _ (le_refl _)]
        rw [hsteps, getD_append_right _ _ _ _ (by omega)]
        have hsub : w.length - s.length = 0 := by omega
        rw [Nat.sub_self, hsub]
        simp only [List.getD_cons_zero, hop, huv, GateOp.eval, List.map_cons, List.map_nil,
          List.any_cons, List.any_nil, Bool.or_false, id_eq, List.foldl_cons, List.foldl_nil,
          Finset.empty_union, Finset.mem_union]
        rw [hw u hu, hw v hv]
        by_cases hdu : l ∈ s.getD u ∅ <;> by_cases hdv : l ∈ s.getD v ∅ <;> simp [hdu, hdv]
    exact wiresFrom_unit_eq_supp_aux l gs w1 s1 (by omega) hgood2 hw1 i (by simp at hi; omega)

private lemma wiresFrom_unit_eq_supp {n : ℕ} (gs : List Gate) (hgood : OR2Good (2 * n) gs)
    (l : Fin (2 * n)) (w : ℕ) (hw : w < 2 * n + gs.length) :
    (wiresFrom gs (List.ofFn (fun z : Fin (2 * n) => decide (z = l)))).getD w false =
      decide (l ∈ (suppFrom gs (initSupp n)).getD w ∅) := by
  apply wiresFrom_unit_eq_supp_aux l gs _ (initSupp n) (by simp [initSupp]) (by simpa using hgood)
  · intro i hi
    simp only [List.length_ofFn] at hi
    rw [getD_ofFn _ i false hi]
    have hget : (initSupp n).getD i ∅ = {⟨i, hi⟩} := by
      dsimp only [initSupp]; exact getD_ofFn _ i ∅ hi
    rw [hget]
    simp only [Finset.mem_singleton]
    by_cases h : (⟨i, hi⟩ : Fin (2 * n)) = l
    · rw [h]
    · have h' : l ≠ ⟨i, hi⟩ := Ne.symm h
      simp [h, h']
  · simpa using hw

private lemma levelFrom_strict_aux : ∀ (gs : List Gate) (lv : List ℕ),
    OR2Good lv.length gs →
    ∀ j < gs.length, ∀ w ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs,
      (levelFrom gs lv).getD w 0 < (levelFrom gs lv).getD (lv.length + j) 0
  | [], _, _, j, hj, _, _ => by simp at hj
  | g :: gs, lv, hgood, j, hj, w, hw => by
    have hg0 : OR2Gate lv.length g := by have := hgood 0 (by simp); simpa using this
    obtain ⟨_, hilen, hin⟩ := hg0
    obtain ⟨u, v, huv⟩ : ∃ u v, g.inputs = [u, v] := by
      cases h1 : g.inputs with
      | nil => simp [h1] at hilen
      | cons a tl =>
        cases tl with
        | nil => simp [h1] at hilen
        | cons b tl2 =>
          cases tl2 with
          | nil => exact ⟨a, b, rfl⟩
          | cons _ _ => simp [h1] at hilen
    have hsp : g :: gs = [g] ++ gs := rfl
    rw [hsp, levelFrom_append]
    set lv1 := levelFrom [g] lv
    have hlv1_len : lv1.length = lv.length + 1 := by rw [length_levelFrom]; simp
    cases j with
    | zero =>
      simp only [List.getD_cons_zero, add_zero] at hw ⊢
      have hwlt : w < lv.length := hin w hw
      rw [getD_levelFrom_lt gs lv1 w (by omega), getD_levelFrom_lt [g] lv w hwlt,
        getD_levelFrom_lt gs lv1 lv.length (by omega)]
      have hstepl : lv1 = lv ++ [(g.inputs.foldl (fun acc x => max acc (lv.getD x 0)) 0) + 1] := rfl
      rw [hstepl, getD_append_right _ _ _ _ (le_refl _), Nat.sub_self, List.getD_cons_zero, huv]
      simp only [huv, List.mem_cons, List.not_mem_nil, or_false] at hw
      simp only [List.foldl_cons, List.foldl_nil]
      rcases hw with rfl | rfl <;> omega
    | succ k =>
      simp only [List.getD_cons_succ] at hw
      have hk : k < gs.length := by simp at hj; omega
      have hgood2 : OR2Good lv1.length gs := by
        intro j' hj'
        have := hgood (j' + 1) (by simp; omega)
        simp only [List.getD_cons_succ] at this
        have hadd : lv.length + (j' + 1) = lv1.length + j' := by omega
        rw [← hadd]; exact this
      have hadd : lv.length + (k + 1) = lv1.length + k := by omega
      rw [hadd]
      exact levelFrom_strict_aux gs lv1 hgood2 k hk w hw

private def AllLvLe (h : ℕ) (lv : List ℕ) : Prop :=
  ∀ w < lv.length, lv.getD w 0 ≤ h

private lemma allLvLe_init (n h : ℕ) : AllLvLe h (initLevel n) := by
  intro w hw
  simp only [initLevel, List.length_replicate] at hw
  simp [initLevel, List.getD, hw]

private lemma allLvLe_or2 {h u v : ℕ} {lv : List ℕ}
    (hlv : AllLvLe h lv) (hu : lv.getD u 0 < h) (hv : lv.getD v 0 < h) :
    AllLvLe h (levelFrom [⟨GateOp.or, [u, v]⟩] lv) := by
  intro w hw
  rw [length_levelFrom] at hw; simp only [List.length_cons, List.length_nil] at hw
  by_cases hlt : w < lv.length
  · rw [getD_levelFrom_lt _ _ _ hlt]; exact hlv w hlt
  · have hweq : w = lv.length := by omega
    subst hweq; rw [getD_levelFrom_or2]; omega

private def targetWire {n : ℕ} (i j : Fin n) : Fin (2 * n) :=
  ⟨2 * j.val + (if j = i then 1 else 0), by have := j.isLt; split_ifs <;> omega⟩

private lemma targetWire_injective {n : ℕ} (i : Fin n) : Function.Injective (targetWire i) := by
  intro j1 j2 heq
  have hv := congrArg Fin.val heq
  dsimp only [targetWire] at hv
  apply Fin.ext
  split_ifs at hv <;> omega

private def targetSet {n : ℕ} (i : Fin n) (S : Finset (Fin n)) : Finset (Fin (2 * n)) :=
  S.image (targetWire i)

private lemma mem_targetSet_iff {n : ℕ} (i : Fin n) (S : Finset (Fin n)) (l : Fin (2 * n)) :
    l ∈ targetSet i S ↔ ∃ j ∈ S, l.val = 2 * j.val + (if j = i then 1 else 0) := by
  simp only [targetSet, Finset.mem_image]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, hv⟩; exact ⟨j, hj, Fin.ext hv.symm⟩

private lemma card_targetSet {n : ℕ} (i : Fin n) (S : Finset (Fin n)) :
    (targetSet i S).card = S.card :=
  Finset.card_image_of_injective S (targetWire_injective i)

private def oddWire {n : ℕ} (i : Fin n) : Fin (2 * n) :=
  ⟨2 * i.val + 1, by have := i.isLt; omega⟩

private lemma oddWire_mem_targetSet {n : ℕ} (i : Fin n) (S : Finset (Fin n)) (hi : i ∈ S) :
    oddWire i ∈ targetSet i S := by
  rw [mem_targetSet_iff]
  exact ⟨i, hi, by simp [oddWire]⟩

private lemma oddWire_mem_targetSet_eq {n : ℕ} (i i' : Fin n) (S : Finset (Fin n))
    (h : oddWire i ∈ targetSet i' S) : i = i' := by
  rw [mem_targetSet_iff] at h
  obtain ⟨j, _, hv⟩ := h
  dsimp only [oddWire] at hv
  by_cases hji : j = i'
  · subst hji; apply Fin.ext; simp at hv; omega
  · simp [hji] at hv; omega

private lemma or2Good_of_makes {n : ℕ} (C : Circuit)
    (hRB : PEqualNP.MetaComplexity.NestedCover.ReadsBack (2 * n) C)
    (hOR2 : ∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2) :
    OR2Good (2 * n) C.gates := by
  intro j hj
  have hmem : C.gates[j] ∈ C.gates := List.getElem_mem hj
  have hget : C.gates.getD j ⟨GateOp.or, []⟩ = C.gates[j] := by
    simp [List.getD, List.getElem?_eq_getElem hj]
  rw [hget]
  have h1 := hOR2 C.gates[j] hmem
  refine ⟨h1.1, h1.2, fun u hu => ?_⟩
  have hrb := hRB j hj u
  have hga : PEqualNP.MetaComplexity.NestedCover.gateAt C j = C.gates[j] := by
    change C.gates.getD j ⟨GateOp.or, []⟩ = C.gates[j]
    exact hget
  rw [hga] at hrb
  exact hrb hu

-- =====================================================================
-- Section 3: Balanced Binary OR-Tree Builder (Depth <= d for |ws| <= 2^d)
-- =====================================================================

private def unionSupp {n : ℕ} (s : List (Finset (Fin (2 * n)))) (ws : List ℕ) : Finset (Fin (2 * n)) :=
  ws.foldl (fun acc w => acc ∪ s.getD w ∅) ∅

private lemma unionSupp_nil {n : ℕ} (s : List (Finset (Fin (2 * n)))) :
    unionSupp s [] = ∅ := rfl

private lemma unionSupp_cons {n : ℕ} (s : List (Finset (Fin (2 * n)))) (w : ℕ) (ws : List ℕ) :
    unionSupp s (w :: ws) = s.getD w ∅ ∪ unionSupp s ws := by
  have haux : ∀ (acc : Finset (Fin (2 * n))) (l : List ℕ),
      l.foldl (fun a x => a ∪ s.getD x ∅) acc = acc ∪ l.foldl (fun a x => a ∪ s.getD x ∅) ∅ := by
    intro acc l; induction l generalizing acc with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, Finset.empty_union]
      rw [ih (acc ∪ s.getD x ∅), ih (s.getD x ∅), Finset.union_assoc]
  dsimp only [unionSupp]
  simp only [List.foldl_cons, Finset.empty_union]
  exact haux (s.getD w ∅) ws

private lemma unionSupp_append {n : ℕ} (s : List (Finset (Fin (2 * n)))) (l1 l2 : List ℕ) :
    unionSupp s (l1 ++ l2) = unionSupp s l1 ∪ unionSupp s l2 := by
  induction l1 with
  | nil => simp [unionSupp_nil]
  | cons x xs ih => simp [unionSupp_cons, ih, Finset.union_assoc]

private lemma unionSupp_congr {n : ℕ} (s1 s2 : List (Finset (Fin (2 * n)))) (ws : List ℕ)
    (h : ∀ w ∈ ws, s1.getD w ∅ = s2.getD w ∅) : unionSupp s1 ws = unionSupp s2 ws := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    rw [unionSupp_cons, unionSupp_cons, h x List.mem_cons_self,
      ih (fun w hw => h w (List.mem_cons_of_mem x hw))]

private def buildOrTree : ℕ → List ℕ → ℕ → List Gate × ℕ
  | 0, ws, _ => ([], ws.getD 0 0)
  | d + 1, ws, m =>
    if ws.length ≤ 1 then ([], ws.getD 0 0)
    else
      let half := ws.length / 2
      let l1 := ws.take half
      let l2 := ws.drop half
      let r1 := buildOrTree d l1 m
      let m1 := m + r1.1.length
      let r2 := buildOrTree d l2 m1
      let m2 := m1 + r2.1.length
      (r1.1 ++ r2.1 ++ [⟨GateOp.or, [r1.2, r2.2]⟩], m2)

private lemma buildOrTree_props {n : ℕ} (h : ℕ) :
    ∀ (d : ℕ) (ws : List ℕ) (m : ℕ),
      d ≤ h → 1 ≤ ws.length → ws.length ≤ 2 ^ d → (∀ u ∈ ws, u < m) →
      let r := buildOrTree d ws m
      OR2Good m r.1 ∧ r.2 < m + r.1.length ∧
      ∀ (s : List (Finset (Fin (2 * n)))) (lv : List ℕ),
        s.length = m → lv.length = m → AllLvLe h lv → (∀ u ∈ ws, lv.getD u 0 = 0) →
        AllLvLe h (levelFrom r.1 lv) ∧
        (levelFrom r.1 lv).getD r.2 0 ≤ d ∧
        (suppFrom r.1 s).getD r.2 ∅ = unionSupp s ws := by
  intro d
  induction d with
  | zero =>
    intro ws m _ h1 hle hlt
    have hlen1 : ws.length = 1 := by simp at hle; omega
    obtain ⟨u, rfl⟩ : ∃ u, ws = [u] := by
      cases ws with
      | nil => simp at hlen1
      | cons a tl =>
        cases tl with
        | nil => exact ⟨a, rfl⟩
        | cons _ _ => simp at hlen1
    dsimp only [buildOrTree]
    refine ⟨or2Good_nil m, by simpa using hlt u List.mem_cons_self, fun s lv _ _ hAll h0 => ?_⟩
    refine ⟨hAll, ?_, ?_⟩
    · simp only [levelFrom, List.foldl_nil, List.getD_cons_zero]
      have := h0 u List.mem_cons_self; omega
    · simp [suppFrom, unionSupp_cons, unionSupp_nil]
  | succ d ih =>
    intro ws m hdh h1 hle hlt
    dsimp only [buildOrTree]
    by_cases hle1 : ws.length ≤ 1
    · rw [if_pos hle1]
      have hlen1 : ws.length = 1 := by omega
      obtain ⟨u, rfl⟩ : ∃ u, ws = [u] := by
        cases ws with
        | nil => simp at hlen1
        | cons a tl =>
          cases tl with
          | nil => exact ⟨a, rfl⟩
          | cons _ _ => simp at hlen1
      refine ⟨or2Good_nil m, by simpa using hlt u List.mem_cons_self, fun s lv _ _ hAll h0 => ?_⟩
      refine ⟨hAll, ?_, ?_⟩
      · simp only [levelFrom, List.foldl_nil, List.getD_cons_zero]
        have := h0 u List.mem_cons_self; omega
      · simp [suppFrom, unionSupp_cons, unionSupp_nil]
    · rw [if_neg hle1]
      set half := ws.length / 2
      set l1 := ws.take half
      set l2 := ws.drop half
      have hl1_len : l1.length = half := by
        dsimp only [l1]; rw [List.length_take]; omega
      have hl2_len : l2.length = ws.length - half := by
        dsimp only [l2]; rw [List.length_drop]
      have hp2 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ]; ring
      have hl1_pos : 1 ≤ l1.length := by omega
      have hl1_le : l1.length ≤ 2 ^ d := by omega
      have hl2_pos : 1 ≤ l2.length := by omega
      have hl2_le : l2.length ≤ 2 ^ d := by omega
      have hl1_lt : ∀ u ∈ l1, u < m := fun u hu => hlt u (List.mem_of_mem_take hu)
      have hl2_lt : ∀ u ∈ l2, u < m := fun u hu => hlt u (List.mem_of_mem_drop hu)
      have h1r := ih l1 m (by omega) hl1_pos hl1_le hl1_lt
      set r1 := buildOrTree d l1 m
      set m1 := m + r1.1.length
      have hl2_lt1 : ∀ u ∈ l2, u < m1 := fun u hu => by have := hl2_lt u hu; omega
      have h2r := ih l2 m1 (by omega) hl2_pos hl2_le hl2_lt1
      set r2 := buildOrTree d l2 m1
      set m2 := m1 + r2.1.length
      have hgood12 : OR2Good m (r1.1 ++ r2.1) := or2Good_append h1r.1 h2r.1
      have hgood_last : OR2Good (m + (r1.1 ++ r2.1).length) [⟨GateOp.or, [r1.2, r2.2]⟩] := by
        apply or2Good_single
        · rw [List.length_append]; have := h1r.2.1; omega
        · rw [List.length_append]; have := h2r.2.1; omega
      have hgood : OR2Good m (r1.1 ++ r2.1 ++ [⟨GateOp.or, [r1.2, r2.2]⟩]) :=
        or2Good_append hgood12 hgood_last
      have hm2_lt : m2 < m + (r1.1 ++ r2.1 ++ [(⟨GateOp.or, [r1.2, r2.2]⟩ : Gate)]).length := by
        simp [m2, m1]; omega
      refine ⟨hgood, hm2_lt, fun s lv hs hlv hAll h0 => ?_⟩
      have h1s := h1r.2.2 s lv hs hlv hAll (fun u hu => h0 u (List.mem_of_mem_take hu))
      set s1 := suppFrom r1.1 s
      set lv1 := levelFrom r1.1 lv
      have hs1_len : s1.length = m1 := by rw [length_suppFrom, hs]
      have hlv1_len : lv1.length = m1 := by rw [length_levelFrom, hlv]
      have hl2_0 : ∀ u ∈ l2, lv1.getD u 0 = 0 := by
        intro u hu
        rw [getD_levelFrom_lt r1.1 lv u (by rw [hlv]; exact hl2_lt u hu)]
        exact h0 u (List.mem_of_mem_drop hu)
      have h2s := h2r.2.2 s1 lv1 hs1_len hlv1_len h1s.1 hl2_0
      set s2 := suppFrom r2.1 s1
      set lv2 := levelFrom r2.1 lv1
      have hs2_len : s2.length = m2 := by rw [length_suppFrom, hs1_len]
      have hlv2_len : lv2.length = m2 := by rw [length_levelFrom, hlv1_len]
      have hr1_lv : lv2.getD r1.2 0 ≤ d := by
        rw [getD_levelFrom_lt r2.1 lv1 r1.2 (by rw [hlv1_len]; exact h1r.2.1)]
        exact h1s.2.1
      have hr2_lv : lv2.getD r2.2 0 ≤ d := h2s.2.1
      rw [levelFrom_append, levelFrom_append, suppFrom_append, suppFrom_append]
      dsimp only [lv2, lv1] at hr1_lv hr2_lv
      refine ⟨allLvLe_or2 h2s.1 (by omega) (by omega), ?_, ?_⟩
      · have heq : m2 = lv2.length := hlv2_len.symm
        change (levelFrom [⟨GateOp.or, [r1.2, r2.2]⟩] lv2).getD m2 0 ≤ d + 1
        rw [heq, getD_levelFrom_or2]; dsimp only [lv2, lv1]; omega
      · have heq : m2 = s2.length := hs2_len.symm
        rw [heq, getD_suppFrom_or2]
        have hs1r : s2.getD r1.2 ∅ = unionSupp s l1 := by
          rw [getD_suppFrom_lt r2.1 s1 r1.2 (by rw [hs1_len]; exact h1r.2.1)]
          exact h1s.2.2
        have hs2r : s2.getD r2.2 ∅ = unionSupp s l2 := by
          rw [h2s.2.2]
          exact unionSupp_congr s1 s l2 (fun u hu =>
            getD_suppFrom_lt r1.1 s u (by rw [hs]; exact hl2_lt u hu))
        rw [hs1r, hs2r, ← unionSupp_append, List.take_append_drop]

private noncomputable def buildRows {n : ℕ} (h : ℕ) (A : Fin n → Finset (Fin n)) :
    List (Fin n) → ℕ → List Gate × (Fin n → ℕ)
  | [], _ => ([], fun _ => 0)
  | i :: rest, m =>
    let ws := ((targetSet i (A i)).toList).map (fun l => l.val)
    let r1 := buildOrTree h ws m
    let r2 := buildRows h A rest (m + r1.1.length)
    (r1.1 ++ r2.1, fun x => if x = i then r1.2 else r2.2 x)

private lemma buildRows_props {n : ℕ} (h : ℕ) (A : Fin n → Finset (Fin n))
    (hA : ∀ i : Fin n, (A i).Nonempty ∧ (A i).card ≤ 2 ^ h) :
    ∀ (is : List (Fin n)) (m : ℕ), 2 * n ≤ m →
      let r := buildRows h A is m
      OR2Good m r.1 ∧
      ∀ (s : List (Finset (Fin (2 * n)))) (lv : List ℕ),
        s.length = m → lv.length = m → AllLvLe h lv →
        (∀ w < 2 * n, lv.getD w 0 = 0) →
        (∀ (w : ℕ) (hw : w < 2 * n), s.getD w ∅ = {⟨w, hw⟩}) →
        AllLvLe h (levelFrom r.1 lv) ∧
        ∀ i ∈ is, r.2 i < m + r.1.length ∧
          (suppFrom r.1 s).getD (r.2 i) ∅ = targetSet i (A i) := by
  intro is
  induction is with
  | nil =>
    intro m _
    dsimp only [buildRows]
    exact ⟨or2Good_nil m, fun s lv _ _ hAll _ _ => ⟨hAll, fun i hi => by simp at hi⟩⟩
  | cons i rest ih =>
    intro m hm
    dsimp only [buildRows]
    set ws := ((targetSet i (A i)).toList).map (fun l => l.val)
    have hws_len : ws.length = (A i).card := by
      simp [ws, card_targetSet]
    have hws_pos : 1 ≤ ws.length := by
      rw [hws_len]; exact Finset.card_pos.mpr (hA i).1
    have hws_le : ws.length ≤ 2 ^ h := by
      rw [hws_len]; exact (hA i).2
    have hws_lt2n : ∀ u ∈ ws, u < 2 * n := by
      intro u hu
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp hu
      exact l.isLt
    have hws_lt : ∀ u ∈ ws, u < m := fun u hu => lt_of_lt_of_le (hws_lt2n u hu) hm
    have hr1 := buildOrTree_props (n := n) h h ws m (le_refl h) hws_pos hws_le hws_lt
    set r1 := buildOrTree h ws m
    have hr2 := ih (m + r1.1.length) (by omega)
    set r2 := buildRows h A rest (m + r1.1.length)
    refine ⟨or2Good_append hr1.1 hr2.1, fun s lv hs hlv hAll hlv0 hs0 => ?_⟩
    have hr1_sem := hr1.2.2 s lv hs hlv hAll (fun u hu => hlv0 u (hws_lt2n u hu))
    set s1 := suppFrom r1.1 s
    set lv1 := levelFrom r1.1 lv
    have hs1_len : s1.length = m + r1.1.length := by rw [length_suppFrom, hs]
    have hlv1_len : lv1.length = m + r1.1.length := by rw [length_levelFrom, hlv]
    have hlv1_0 : ∀ w < 2 * n, lv1.getD w 0 = 0 := fun w hw => by
      rw [getD_levelFrom_lt r1.1 lv w (by omega)]; exact hlv0 w hw
    have hs1_0 : ∀ (w : ℕ) (hw : w < 2 * n), s1.getD w ∅ = {⟨w, hw⟩} := fun w hw => by
      rw [getD_suppFrom_lt r1.1 s w (by omega)]; exact hs0 w hw
    have hr2_sem := hr2.2 s1 lv1 hs1_len hlv1_len hr1_sem.1 hlv1_0 hs1_0
    rw [levelFrom_append, suppFrom_append]
    refine ⟨hr2_sem.1, fun x hx => ?_⟩
    by_cases hxi : x = i
    · subst hxi
      simp only [ite_true]
      refine ⟨by rw [List.length_append]; have := hr1.2.1; omega, ?_⟩
      rw [getD_suppFrom_lt r2.1 s1 r1.2 (by rw [hs1_len]; exact hr1.2.1), hr1_sem.2.2]
      have hunion : ∀ l : List (Fin (2 * n)),
          unionSupp s (l.map (fun z => z.val)) = l.toFinset := by
        intro l; induction l with
        | nil => simp [unionSupp_nil]
        | cons z zs ihz =>
          simp only [List.map_cons, unionSupp_cons, ihz, List.toFinset_cons]
          rw [hs0 z.val z.isLt]
          ext y; simp
      dsimp only [ws]
      rw [hunion]
      ext y; simp
    · simp only [hxi, ite_false]
      have hxrest : x ∈ rest := by
        rcases List.mem_cons.mp hx with rfl | h'
        · exact absurd rfl hxi
        · exact h'
      have hx2 := hr2_sem.2 x hxrest
      refine ⟨by rw [List.length_append]; omega, hx2.2⟩

private lemma exists_shallow_circuit {n h : ℕ} (A : Fin n → Finset (Fin n))
    (hA : ∀ i : Fin n, (A i).Nonempty ∧ (A i).card ≤ 2 ^ h) :
    ∃ C : Circuit,
      (PEqualNP.MetaComplexity.NestedCover.ReadsBack (2 * n) C ∧
        (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
        ∀ b : Bool, ∀ i : Fin n, ∃ w < 2 * n + C.size, ∀ l : Fin (2 * n),
          (C.wires (List.ofFn (fun z : Fin (2 * n) => decide (z = l)))).getD w false =
            decide (∃ j ∈ A i, l.val = 2 * j.val + (if j = i then 1 else 0))) ∧
      ∃ level : ℕ → ℕ, (∀ w < 2 * n, level w = 0) ∧
        ∀ j < C.size, level (2 * n + j) ≤ h ∧
          ∀ w ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs, level w < level (2 * n + j) := by
  have hr := buildRows_props (n := n) h A hA (List.finRange n) (2 * n) (le_refl _)
  set r := buildRows h A (List.finRange n) (2 * n)
  let C : Circuit := ⟨r.1, 0⟩
  have hgood : OR2Good (2 * n) r.1 := hr.1
  have hsem := hr.2 (initSupp n) (initLevel n) (by simp [initSupp]) (by simp [initLevel])
    (allLvLe_init n h)
    (fun w hw => by simp [initLevel, List.getD, hw])
    (fun w hw => by dsimp only [initSupp]; exact getD_ofFn _ w ∅ hw)
  have hRB : PEqualNP.MetaComplexity.NestedCover.ReadsBack (2 * n) C := by
    intro j hj u hu; exact (hgood j hj).2.2 u hu
  have hOR2 : ∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2 := by
    intro g hg
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg
    have hgj := hgood j hj
    have hget : C.gates.getD j ⟨GateOp.or, []⟩ = C.gates[j] := by
      simp [List.getD, List.getElem?_eq_getElem hj]
    change (C.gates.getD j ⟨GateOp.or, []⟩).op = GateOp.or ∧
      (C.gates.getD j ⟨GateOp.or, []⟩).inputs.length = 2 ∧ _ at hgj
    rw [hget] at hgj
    exact ⟨hgj.1, hgj.2.1⟩
  have hwire : ∀ b : Bool, ∀ i : Fin n, ∃ w < 2 * n + C.size, ∀ l : Fin (2 * n),
      (C.wires (List.ofFn (fun z : Fin (2 * n) => decide (z = l)))).getD w false =
        decide (∃ j ∈ A i, l.val = 2 * j.val + (if j = i then 1 else 0)) := by
    intro _ i
    have hi := hsem.2 i (List.mem_finRange i)
    refine ⟨r.2 i, hi.1, fun l => ?_⟩
    change (wiresFrom r.1 (List.ofFn (fun z : Fin (2 * n) => decide (z = l)))).getD (r.2 i) false = _
    rw [wiresFrom_unit_eq_supp r.1 hgood l (r.2 i) hi.1, hi.2]
    by_cases hmem : l ∈ targetSet i (A i)
    · rw [decide_eq_true hmem, decide_eq_true ((mem_targetSet_iff i (A i) l).mp hmem)]
    · rw [decide_eq_false hmem, decide_eq_false (fun hx => hmem ((mem_targetSet_iff i (A i) l).mpr hx))]
  let level : ℕ → ℕ := fun w => (levelFrom r.1 (initLevel n)).getD w 0
  have hlv0 : ∀ w < 2 * n, level w = 0 := by
    intro w hw
    dsimp only [level]
    rw [getD_levelFrom_lt r.1 (initLevel n) w (by simp [initLevel, hw])]
    simp [initLevel, List.getD, hw]
  have hlv_gate : ∀ j < C.size, level (2 * n + j) ≤ h ∧
      ∀ w ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs, level w < level (2 * n + j) := by
    intro j hj
    constructor
    · exact hsem.1 (2 * n + j) (by rw [length_levelFrom]; simp [initLevel]; exact hj)
    · intro w hw
      have hst := levelFrom_strict_aux r.1 (initLevel n) (by simpa [initLevel] using hgood) j hj w hw
      simpa [level, initLevel] using hst
  exact ⟨C, ⟨hRB, hOR2, hwire⟩, level, hlv0, hlv_gate⟩

-- =====================================================================
-- Section 4: Part B (Private Path Depth Lower Bound)
-- =====================================================================

private lemma pow2_spare_mono (r a b : ℕ) (hra : r ≤ a) (hab : a ≤ b) :
    2 ^ a + 2 ^ (b - r) ≤ 2 ^ b + 2 ^ (a - r) := by
  have ha : 2 ^ a = 2 ^ r * 2 ^ (a - r) := by rw [← pow_add, Nat.add_sub_cancel' hra]
  have hb : 2 ^ b = 2 ^ r * 2 ^ (b - r) := by rw [← pow_add, Nat.add_sub_cancel' (le_trans hra hab)]
  have h1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by omega)
  have h2 : 2 ^ (a - r) ≤ 2 ^ (b - r) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [ha, hb]
  nlinarith

private lemma supp_card_le_pow_level {n : ℕ} (C : Circuit)
    (hgood : OR2Good (2 * n) C.gates) (level : ℕ → ℕ)
    (hlv0 : ∀ w < 2 * n, level w = 0)
    (hlv_st : ∀ j < C.size, ∀ w ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs,
      level w < level (2 * n + j)) :
    ∀ w < 2 * n + C.size, ((suppFrom C.gates (initSupp n)).getD w ∅).card ≤ 2 ^ (level w) := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw
    by_cases hlt : w < 2 * n
    · rw [hlv0 w hlt, pow_zero]
      rw [getD_suppFrom_lt C.gates (initSupp n) w (by simp [initSupp, hlt])]
      have hget : (initSupp n).getD w ∅ = {⟨w, hlt⟩} := by
        dsimp only [initSupp]; exact getD_ofFn _ w ∅ hlt
      rw [hget]; simp
    · have hcs : C.size = C.gates.length := rfl
      have hj : w - 2 * n < C.gates.length := by omega
      have hw_eq : 2 * n + (w - 2 * n) = w := by omega
      obtain ⟨u, v, huv, hu, hv, hsup⟩ :=
        getD_suppFrom_gate C.gates (initSupp n) (by simpa [initSupp] using hgood) (w - 2 * n) hj
      rw [show (initSupp n).length = 2 * n by simp [initSupp]] at hu hv hsup
      rw [hw_eq] at hu hv hsup
      have hga : (PEqualNP.MetaComplexity.NestedCover.gateAt C (w - 2 * n)).inputs = [u, v] := huv
      have hlu : level u < level w := by
        have := hlv_st (w - 2 * n) hj u (by rw [hga]; simp)
        rwa [hw_eq] at this
      have hlv : level v < level w := by
        have := hlv_st (w - 2 * n) hj v (by rw [hga]; simp)
        rwa [hw_eq] at this
      have hcu := ih u hu (by omega)
      have hcv := ih v hv (by omega)
      have hpu : 2 ^ (level u) ≤ 2 ^ (level w - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hpv : 2 ^ (level v) ≤ 2 ^ (level w - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2w : 2 ^ (level w - 1) + 2 ^ (level w - 1) = 2 ^ (level w) := by
        have hpos : 1 ≤ level w := by omega
        have heq : level w = (level w - 1) + 1 := by omega
        conv_rhs => rw [heq, pow_succ]
        ring
      rw [hsup]
      calc ((suppFrom C.gates (initSupp n)).getD u ∅ ∪ (suppFrom C.gates (initSupp n)).getD v ∅).card
          ≤ ((suppFrom C.gates (initSupp n)).getD u ∅).card +
            ((suppFrom C.gates (initSupp n)).getD v ∅).card := Finset.card_union_le _ _
        _ ≤ 2 ^ (level u) + 2 ^ (level v) := Nat.add_le_add hcu hcv
        _ ≤ 2 ^ (level w - 1) + 2 ^ (level w - 1) := Nat.add_le_add hpu hpv
        _ = 2 ^ (level w) := h2w

private lemma private_path_bound {n : ℕ} (C : Circuit)
    (hgood : OR2Good (2 * n) C.gates) (level : ℕ → ℕ)
    (hlv0 : ∀ w < 2 * n, level w = 0)
    (hlv_st : ∀ j < C.size, ∀ w ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs,
      level w < level (2 * n + j))
    (i : Fin n) (T : Finset (Fin (2 * n))) :
    ∀ w < 2 * n + C.size,
      oddWire i ∈ (suppFrom C.gates (initSupp n)).getD w ∅ →
      (suppFrom C.gates (initSupp n)).getD w ∅ ⊆ T →
      ∃ P : Finset ℕ,
        (∀ j ∈ P, j < C.size ∧ 2 * n + j ≤ w ∧
          oddWire i ∈ (suppFrom C.gates (initSupp n)).getD (2 * n + j) ∅ ∧
          (suppFrom C.gates (initSupp n)).getD (2 * n + j) ∅ ⊆ T) ∧
        P.card ≤ level w ∧
        ((suppFrom C.gates (initSupp n)).getD w ∅).card + 2 ^ (level w - P.card) ≤ 2 ^ (level w) + 1 := by
  set supp := suppFrom C.gates (initSupp n)
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw hodd hsub
    by_cases hlt : w < 2 * n
    · refine ⟨∅, fun j hj => by simp at hj, by simp, ?_⟩
      rw [hlv0 w hlt]
      have hget : supp.getD w ∅ = {⟨w, hlt⟩} := by
        dsimp only [supp]
        rw [getD_suppFrom_lt C.gates (initSupp n) w (by simp [initSupp, hlt])]
        dsimp only [initSupp]; exact getD_ofFn _ w ∅ hlt
      rw [hget]; simp
    · have hcs : C.size = C.gates.length := rfl
      have hj : w - 2 * n < C.gates.length := by omega
      set j := w - 2 * n
      have hw_eq : 2 * n + j = w := by omega
      obtain ⟨u, v, huv, hu, hv, hsup⟩ :=
        getD_suppFrom_gate C.gates (initSupp n) (by simpa [initSupp] using hgood) j hj
      rw [show (initSupp n).length = 2 * n by simp [initSupp]] at hu hv hsup
      rw [hw_eq] at hu hv hsup
      have hga : (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs = [u, v] := huv
      have hlu : level u < level w := by
        have := hlv_st j hj u (by rw [hga]; simp); rwa [hw_eq] at this
      have hlv : level v < level w := by
        have := hlv_st j hj v (by rw [hga]; simp); rwa [hw_eq] at this
      have hL1 : 1 ≤ level w := by omega
      have hstep : ∀ a b, a < w → b < w → level a < level w → level b < level w →
          supp.getD w ∅ = supp.getD a ∅ ∪ supp.getD b ∅ →
          oddWire i ∈ supp.getD a ∅ →
          ∃ P : Finset ℕ,
            (∀ j' ∈ P, j' < C.size ∧ 2 * n + j' ≤ w ∧
              oddWire i ∈ supp.getD (2 * n + j') ∅ ∧ supp.getD (2 * n + j') ∅ ⊆ T) ∧
            P.card ≤ level w ∧
            (supp.getD w ∅).card + 2 ^ (level w - P.card) ≤ 2 ^ (level w) + 1 := by
        intro a b ha hb hla hlb hsu hoda
        have hsuba : supp.getD a ∅ ⊆ T :=
          Finset.Subset.trans (by rw [hsu]; exact Finset.subset_union_left) hsub
        obtain ⟨P', hP'm, hP'c, hP'b⟩ := ih a ha (by omega) hoda hsuba
        have hj_not : j ∉ P' := by
          intro hjm
          have := (hP'm j hjm).2.1
          omega
        refine ⟨insert j P', ?_, ?_, ?_⟩
        · intro j' hj'
          rcases Finset.mem_insert.mp hj' with rfl | h'
          · exact ⟨hj, by omega, by rw [hw_eq]; exact hodd, by rw [hw_eq]; exact hsub⟩
          · have h1 := hP'm j' h'
            exact ⟨h1.1, by omega, h1.2.2.1, h1.2.2.2⟩
        · rw [Finset.card_insert_of_notMem hj_not]; omega
        · rw [Finset.card_insert_of_notMem hj_not]
          have hcb : (supp.getD b ∅).card ≤ 2 ^ (level w - 1) :=
            le_trans (supp_card_le_pow_level C hgood level hlv0 hlv_st b (by omega))
              (Nat.pow_le_pow_right (by omega) (by omega))
          have hmono := pow2_spare_mono P'.card (level a) (level w - 1) hP'c (by omega)
          have hsub_eq : level w - (P'.card + 1) = (level w - 1) - P'.card := by omega
          rw [hsub_eq]
          have h2w : 2 ^ (level w - 1) + 2 ^ (level w - 1) = 2 ^ (level w) := by
            have heq : level w = (level w - 1) + 1 := by omega
            conv_rhs => rw [heq, pow_succ]
            ring
          have hcard_u : (supp.getD w ∅).card ≤ (supp.getD a ∅).card + (supp.getD b ∅).card := by
            rw [hsu]; exact Finset.card_union_le _ _
          omega
      have hodd' : oddWire i ∈ supp.getD u ∅ ∪ supp.getD v ∅ := by rwa [← hsup]
      rcases Finset.mem_union.mp hodd' with hu_mem | hv_mem
      · exact hstep u v hu hv hlu hlv hsup hu_mem
      · exact hstep v u hv hu hlv hlu (by rw [hsup, Finset.union_comm]) hv_mem

private lemma partB_bound {n : ℕ} (M : Bool → Fin n → Finset (Fin n)) (C : Circuit)
    (hdiag : ∀ i : Fin n, i ∈ M false i)
    (hRB : PEqualNP.MetaComplexity.NestedCover.ReadsBack (2 * n) C)
    (hOR2 : ∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2)
    (hwire : ∀ b i, ∃ w < 2 * n + C.size, ∀ l : Fin (2 * n),
      (C.wires (List.ofFn (fun z : Fin (2 * n) => decide (z = l)))).getD w false =
        decide (∃ j ∈ M b i, l.val = 2 * j.val + (if j = i then 1 else 0)))
    (d : ℕ) (level : ℕ → ℕ) (hlv0 : ∀ w < 2 * n, level w = 0)
    (hlv_gate : ∀ j < C.size, level (2 * n + j) ≤ d ∧
      ∀ w ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs, level w < level (2 * n + j)) :
    2 ^ (n * d) ≤ 2 ^ C.size * Finset.univ.prod (fun i : Fin n => 2 ^ d + 1 - (M false i).card) := by
  have hgood := or2Good_of_makes C hRB hOR2
  set supp := suppFrom C.gates (initSupp n)
  have hlv_le_d : ∀ w < 2 * n + C.size, level w ≤ d := by
    intro w hw
    by_cases hlt : w < 2 * n
    · rw [hlv0 w hlt]; exact Nat.zero_le d
    · have hj : w - 2 * n < C.size := by omega
      have heq : 2 * n + (w - 2 * n) = w := by omega
      have := (hlv_gate (w - 2 * n) hj).1
      rwa [heq] at this
  have hex : ∀ i : Fin n, ∃ P : Finset ℕ,
      (∀ j ∈ P, j < C.size ∧ oddWire i ∈ supp.getD (2 * n + j) ∅ ∧
        supp.getD (2 * n + j) ∅ ⊆ targetSet i (M false i)) ∧
      2 ^ d ≤ 2 ^ P.card * (2 ^ d + 1 - (M false i).card) := by
    intro i
    obtain ⟨w, hw, hev⟩ := hwire false i
    have hsup_eq : supp.getD w ∅ = targetSet i (M false i) := by
      ext l
      have h1 := wiresFrom_unit_eq_supp C.gates hgood l w hw
      have h2 := hev l
      change (wiresFrom C.gates (List.ofFn (fun z : Fin (2 * n) => decide (z = l)))).getD w false = _ at h2
      rw [h1] at h2
      rw [mem_targetSet_iff]
      constructor
      · intro hl
        have ht : decide (l ∈ supp.getD w ∅) = true := decide_eq_true hl
        rw [ht] at h2
        exact of_decide_eq_true h2.symm
      · intro hr
        have ht : decide (∃ j ∈ M false i, l.val = 2 * j.val + if j = i then 1 else 0) = true :=
          decide_eq_true hr
        rw [ht] at h2
        exact of_decide_eq_true h2
    have hodd : oddWire i ∈ supp.getD w ∅ := by
      rw [hsup_eq]; exact oddWire_mem_targetSet i (M false i) (hdiag i)
    obtain ⟨P, hPm, hPc, hPb⟩ := private_path_bound C hgood level hlv0
      (fun j hj => (hlv_gate j hj).2) i (targetSet i (M false i)) w hw hodd (le_of_eq hsup_eq)
    refine ⟨P, fun j hj => ⟨(hPm j hj).1, (hPm j hj).2.2.1, (hPm j hj).2.2.2⟩, ?_⟩
    rw [hsup_eq, card_targetSet] at hPb
    have hmono := pow2_spare_mono P.card (level w) d hPc (hlv_le_d w hw)
    have hbd : (M false i).card + 2 ^ (d - P.card) ≤ 2 ^ d + 1 := by omega
    have hsub_le : 2 ^ (d - P.card) ≤ 2 ^ d + 1 - (M false i).card := by omega
    have hPcd : P.card ≤ d := le_trans hPc (hlv_le_d w hw)
    calc 2 ^ d = 2 ^ P.card * 2 ^ (d - P.card) := by rw [← pow_add, Nat.add_sub_cancel' hPcd]
      _ ≤ 2 ^ P.card * (2 ^ d + 1 - (M false i).card) := Nat.mul_le_mul_left _ hsub_le
  choose Pf hPfm hPfb using hex
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n))) Pf := by
    intro i1 _ i2 _ hne
    change Disjoint (Pf i1) (Pf i2)
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    have h1 := hPfm i1 j hj1
    have h2 := hPfm i2 j hj2
    exact hne (oddWire_mem_targetSet_eq i1 i2 (M false i2) (h2.2.2 h1.2.1))
  have hsum_le : Finset.univ.sum (fun i : Fin n => (Pf i).card) ≤ C.size := by
    rw [← Finset.card_biUnion hdisj]
    have hsub : Finset.univ.biUnion Pf ⊆ Finset.range C.size := by
      intro j hj
      obtain ⟨i, _, hji⟩ := Finset.mem_biUnion.mp hj
      exact Finset.mem_range.mpr (hPfm i j hji).1
    exact le_trans (Finset.card_le_card hsub) (by simp)
  calc 2 ^ (n * d)
      = Finset.univ.prod (fun _ : Fin n => 2 ^ d) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
    _ ≤ Finset.univ.prod (fun i : Fin n => 2 ^ (Pf i).card * (2 ^ d + 1 - (M false i).card)) :=
          Finset.prod_le_prod' fun i _ => hPfb i
    _ = (Finset.univ.prod (fun i : Fin n => 2 ^ (Pf i).card)) *
          Finset.univ.prod (fun i : Fin n => 2 ^ d + 1 - (M false i).card) := Finset.prod_mul_distrib
    _ = 2 ^ (Finset.univ.sum (fun i : Fin n => (Pf i).card)) *
          Finset.univ.prod (fun i : Fin n => 2 ^ d + 1 - (M false i).card) := by
          rw [Finset.prod_pow_eq_pow_sum]
    _ ≤ 2 ^ C.size * Finset.univ.prod (fun i : Fin n => 2 ^ d + 1 - (M false i).card) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hsum_le)

-- =====================================================================
-- Section 5: Pair Blocks, Prescriptions, and Shallow Fits Completion
-- =====================================================================

private def pairSet (m : ℕ) : Finset (Fin m × Fin m) :=
  Finset.univ.filter (fun p : Fin m × Fin m => p.1.val < p.2.val)

private lemma card_pairSet (m : ℕ) : (pairSet m).card = m.choose 2 := by
  have hpc : ((Finset.univ : Finset (Fin m)).powersetCard 2).card = m.choose 2 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hpc]
  refine Finset.card_bij (fun e _ => ({e.1, e.2} : Finset (Fin m))) ?_ ?_ ?_
  · intro e he
    have hlt := (Finset.mem_filter.mp he).2
    have hne : e.1 ≠ e.2 := fun h => by rw [h] at hlt; omega
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, Finset.card_pair hne⟩
  · intro e1 h1 e2 h2 heq
    have hl1 := (Finset.mem_filter.mp h1).2
    have hl2 := (Finset.mem_filter.mp h2).2
    have hm11 : e1.1 ∈ ({e2.1, e2.2} : Finset (Fin m)) := by rw [← heq]; simp
    have hm12 : e1.2 ∈ ({e2.1, e2.2} : Finset (Fin m)) := by rw [← heq]; simp
    have hm21 : e2.1 ∈ ({e1.1, e1.2} : Finset (Fin m)) := by rw [heq]; simp
    have hm22 : e2.2 ∈ ({e1.1, e1.2} : Finset (Fin m)) := by rw [heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm11 hm12 hm21 hm22
    have h11 : e1.1.val = e2.1.val ∨ e1.1.val = e2.2.val := by
      rcases hm11 with h | h <;> [left; right] <;> exact congrArg Fin.val h
    have h12 : e1.2.val = e2.1.val ∨ e1.2.val = e2.2.val := by
      rcases hm12 with h | h <;> [left; right] <;> exact congrArg Fin.val h
    have h21 : e2.1.val = e1.1.val ∨ e2.1.val = e1.2.val := by
      rcases hm21 with h | h <;> [left; right] <;> exact congrArg Fin.val h
    have h22 : e2.2.val = e1.1.val ∨ e2.2.val = e1.2.val := by
      rcases hm22 with h | h <;> [left; right] <;> exact congrArg Fin.val h
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · intro S hS
    rw [Finset.mem_powersetCard] at hS
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hS.2
    by_cases hlt : a.val < b.val
    · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
    · have hgt : b.val < a.val := by
        have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
        omega
      refine ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, ?_⟩
      ext x; simp [or_comm]

private def evVtx {n : ℕ} (p : Fin (n / 2)) : Fin n := ⟨2 * p.val, by have := p.isLt; omega⟩
private def odVtx {n : ℕ} (p : Fin (n / 2)) : Fin n := ⟨2 * p.val + 1, by have := p.isLt; omega⟩

private def blockEdges {n : ℕ} (e : Fin (n / 2) × Fin (n / 2)) (b : Bool) : Finset (Fin n × Fin n) :=
  let p := e.1
  let q := e.2
  if b = false then
    {(evVtx p, evVtx q), (odVtx p, odVtx q), (evVtx q, odVtx p), (odVtx q, evVtx p)}
  else
    {(evVtx p, odVtx q), (odVtx p, evVtx q), (evVtx q, evVtx p), (odVtx q, odVtx p)}

private def crossEdges {n : ℕ} (e : Fin (n / 2) × Fin (n / 2)) : Finset (Fin n × Fin n) :=
  blockEdges e false ∪ blockEdges e true

private lemma blockEdges_props {n : ℕ} (e : Fin (n / 2) × Fin (n / 2)) (he : e ∈ pairSet (n / 2)) :
    Disjoint (blockEdges (n := n) e false) (blockEdges (n := n) e true) ∧
    (blockEdges (n := n) e false).card = 4 ∧
    (blockEdges (n := n) e true).card = 4 ∧
    (crossEdges (n := n) e).card = 8 ∧
    ∀ ij ∈ crossEdges (n := n) e,
      ij.1.val < 2 * (n / 2) ∧ ij.2.val < 2 * (n / 2) ∧
      ((ij.1.val / 2 = e.1.val ∧ ij.2.val / 2 = e.2.val) ∨
       (ij.1.val / 2 = e.2.val ∧ ij.2.val / 2 = e.1.val)) := by
  have hlt : e.1.val < e.2.val := (Finset.mem_filter.mp he).2
  have hp : e.1.val < n / 2 := e.1.isLt
  have hq : e.2.val < n / 2 := e.2.isLt
  have hne_ev_ev : evVtx (n := n) e.1 ≠ evVtx e.2 := by intro h; have := congrArg Fin.val h; simp [evVtx] at this; omega
  have hne_ev_od1 : evVtx (n := n) e.1 ≠ odVtx e.1 := by intro h; have := congrArg Fin.val h; simp [evVtx, odVtx] at this
  have hne_ev_od2 : evVtx (n := n) e.1 ≠ odVtx e.2 := by intro h; have := congrArg Fin.val h; simp [evVtx, odVtx] at this; omega
  have hne_od_ev : odVtx (n := n) e.1 ≠ evVtx e.2 := by intro h; have := congrArg Fin.val h; simp [evVtx, odVtx] at this; omega
  have hne_od_od : odVtx (n := n) e.1 ≠ odVtx e.2 := by intro h; have := congrArg Fin.val h; simp [odVtx] at this; omega
  have hne_ev2_od2 : evVtx (n := n) e.2 ≠ odVtx e.2 := by intro h; have := congrArg Fin.val h; simp [evVtx, odVtx] at this
  have hdisj : Disjoint (blockEdges (n := n) e false) (blockEdges (n := n) e true) := by
    rw [Finset.disjoint_left]
    intro ij h0 h1
    simp only [blockEdges, ite_true, Bool.true_eq_false, ite_false,
      Finset.mem_insert, Finset.mem_singleton] at h0 h1
    rcases h0 with rfl | rfl | rfl | rfl <;> rcases h1 with h | h | h | h <;>
      obtain ⟨ha, hb⟩ := Prod.mk.inj h <;>
      first
      | exact hne_ev_ev ha | exact hne_ev_ev ha.symm
      | exact hne_ev_od1 ha | exact hne_ev_od1 ha.symm
      | exact hne_ev_od2 ha | exact hne_ev_od2 ha.symm
      | exact hne_od_ev ha | exact hne_od_ev ha.symm
      | exact hne_od_od ha | exact hne_od_od ha.symm
      | exact hne_ev2_od2 ha | exact hne_ev2_od2 ha.symm
      | exact hne_ev_ev hb | exact hne_ev_ev hb.symm
      | exact hne_ev_od1 hb | exact hne_ev_od1 hb.symm
      | exact hne_ev_od2 hb | exact hne_ev_od2 hb.symm
      | exact hne_od_ev hb | exact hne_od_ev hb.symm
      | exact hne_od_od hb | exact hne_od_od hb.symm
      | exact hne_ev2_od2 hb | exact hne_ev2_od2 hb.symm
  have hcard4 : ∀ a b c d : Fin n × Fin n,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ({a, b, c, d} : Finset (Fin n × Fin n)).card = 4 := by
    intro a b c d hab hac had hbc hbd hcd
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton] <;>
    simp [hab, hac, had, hbc, hbd, hcd]
  have hc0 : (blockEdges (n := n) e false).card = 4 := by
    simp only [blockEdges, ite_true]
    apply hcard4 <;> intro h <;> obtain ⟨ha, hb⟩ := Prod.mk.inj h <;>
      first
      | exact hne_ev_od1 ha | exact hne_ev_od1 ha.symm
      | exact hne_ev_ev ha | exact hne_ev_ev ha.symm
      | exact hne_ev_od2 ha | exact hne_ev_od2 ha.symm
      | exact hne_od_ev ha | exact hne_od_ev ha.symm
      | exact hne_od_od ha | exact hne_od_od ha.symm
      | exact hne_ev2_od2 ha | exact hne_ev2_od2 ha.symm
  have hc1 : (blockEdges (n := n) e true).card = 4 := by
    simp only [blockEdges, Bool.true_eq_false, ite_false]
    apply hcard4 <;> intro h <;> obtain ⟨ha, hb⟩ := Prod.mk.inj h <;>
      first
      | exact hne_ev_od1 ha | exact hne_ev_od1 ha.symm
      | exact hne_ev_ev ha | exact hne_ev_ev ha.symm
      | exact hne_ev_od2 ha | exact hne_ev_od2 ha.symm
      | exact hne_od_ev ha | exact hne_od_ev ha.symm
      | exact hne_od_od ha | exact hne_od_od ha.symm
      | exact hne_ev2_od2 ha | exact hne_ev2_od2 ha.symm
  have hcc : (crossEdges (n := n) e).card = 8 := by
    dsimp only [crossEdges]; rw [Finset.card_union_of_disjoint hdisj, hc0, hc1]
  refine ⟨hdisj, hc0, hc1, hcc, fun ij hij => ?_⟩
  dsimp only [crossEdges, blockEdges] at hij
  simp only [ite_true, Bool.true_eq_false, ite_false, Finset.mem_union,
    Finset.mem_insert, Finset.mem_singleton] at hij
  rcases hij with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) <;>
    simp only [evVtx, odVtx] <;>
    refine ⟨by omega, by omega, ?_⟩ <;>
    first | left; omega | right; omega

private lemma mem_crossEdges_iff {n : ℕ} (e : Fin (n / 2) × Fin (n / 2)) (he : e ∈ pairSet (n / 2))
    (ij : Fin n × Fin n) :
    ij ∈ crossEdges (n := n) e ↔
      ij.1.val < 2 * (n / 2) ∧ ij.2.val < 2 * (n / 2) ∧
      ((ij.1.val / 2 = e.1.val ∧ ij.2.val / 2 = e.2.val) ∨
       (ij.1.val / 2 = e.2.val ∧ ij.2.val / 2 = e.1.val)) := by
  rcases ij with ⟨i, j⟩
  constructor
  · exact (blockEdges_props e he).2.2.2.2 (i, j)
  · rintro ⟨h1, h2, hdir⟩
    dsimp only at h1 h2 hdir
    dsimp only [crossEdges, blockEdges]
    simp only [ite_true, Bool.true_eq_false, ite_false, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    have hdiv1 : i = evVtx ⟨i.val / 2, by omega⟩ ∨ i = odVtx ⟨i.val / 2, by omega⟩ := by
      by_cases hp : i.val % 2 = 0
      · left; exact Fin.ext (by dsimp [evVtx]; omega)
      · right; exact Fin.ext (by dsimp [odVtx]; omega)
    have hdiv2 : j = evVtx ⟨j.val / 2, by omega⟩ ∨ j = odVtx ⟨j.val / 2, by omega⟩ := by
      by_cases hp : j.val % 2 = 0
      · left; exact Fin.ext (by dsimp [evVtx]; omega)
      · right; exact Fin.ext (by dsimp [odVtx]; omega)
    rcases hdir with ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩
    · have hf1 : (⟨i.val / 2, by omega⟩ : Fin (n / 2)) = e.1 := Fin.ext hd1
      have hf2 : (⟨j.val / 2, by omega⟩ : Fin (n / 2)) = e.2 := Fin.ext hd2
      rw [hf1] at hdiv1; rw [hf2] at hdiv2
      rcases hdiv1 with rfl | rfl <;> rcases hdiv2 with rfl | rfl <;> simp
    · have hf1 : (⟨i.val / 2, by omega⟩ : Fin (n / 2)) = e.2 := Fin.ext hd1
      have hf2 : (⟨j.val / 2, by omega⟩ : Fin (n / 2)) = e.1 := Fin.ext hd2
      rw [hf1] at hdiv1; rw [hf2] at hdiv2
      rcases hdiv1 with rfl | rfl <;> rcases hdiv2 with rfl | rfl <;> simp

private lemma crossEdges_pairwiseDisjoint (n : ℕ) :
    Set.PairwiseDisjoint (↑(pairSet (n / 2))) (crossEdges (n := n)) := by
  intro e1 h1 e2 h2 hne
  change Disjoint (crossEdges (n := n) e1) (crossEdges (n := n) e2)
  rw [Finset.disjoint_left]
  intro ij hm1 hm2
  have hp1 := (blockEdges_props e1 h1).2.2.2.2 ij hm1
  have hp2 := (blockEdges_props e2 h2).2.2.2.2 ij hm2
  have hl1 := (Finset.mem_filter.mp h1).2
  have hl2 := (Finset.mem_filter.mp h2).2
  apply hne
  ext <;> rcases hp1.2.2 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases hp2.2.2 with ⟨a2, b2⟩ | ⟨a2, b2⟩ <;> omega

private def omitCount {n : ℕ} (R : Fin n → Finset (Fin n)) : ℕ :=
  Finset.univ.sum (fun i : Fin n =>
    (Finset.univ.filter (fun j : Fin n =>
      i.val < 2 * (n / 2) ∧ j.val < 2 * (n / 2) ∧ i.val / 2 ≠ j.val / 2 ∧ j ∉ R i)).card)

private lemma omitCount_eq_sum_pairs {n : ℕ} (R : Fin n → Finset (Fin n)) :
    omitCount R = (pairSet (n / 2)).sum (fun e =>
      ((crossEdges (n := n) e).filter (fun ij => ij.2 ∉ R ij.1)).card) := by
  let S : Finset (Fin n × Fin n) := Finset.univ.filter (fun ij : Fin n × Fin n =>
    ij.1.val < 2 * (n / 2) ∧ ij.2.val < 2 * (n / 2) ∧ ij.1.val / 2 ≠ ij.2.val / 2 ∧ ij.2 ∉ R ij.1)
  have h1 : omitCount R = S.card := by
    dsimp only [omitCount]
    have hfib : S.card = Finset.univ.sum (fun i : Fin n => (S.filter (fun ij => ij.1 = i)).card) := by
      rw [← Finset.card_biUnion]
      · congr 1; ext ij; simp
      · intro i1 _ i2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro ij h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hfib]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.card_bij (fun j _ => (i, j)) ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter] at hj ⊢
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.2⟩, rfl⟩
    · intro j1 _ j2 _ h; exact (Prod.mk.inj h).2
    · intro ij hij
      rw [Finset.mem_filter] at hij
      rcases hij with ⟨hS, rfl⟩
      exact ⟨ij.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hS).2⟩, rfl⟩
  have h2 : S = (pairSet (n / 2)).biUnion (fun e => (crossEdges (n := n) e).filter (fun ij => ij.2 ∉ R ij.1)) := by
    ext ij
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · rintro ⟨h1, h2, hne, hnot⟩
      by_cases hlt : ij.1.val / 2 < ij.2.val / 2
      · refine ⟨(⟨ij.1.val / 2, by omega⟩, ⟨ij.2.val / 2, by omega⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, ?_, hnot⟩
        rw [mem_crossEdges_iff _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)]
        exact ⟨h1, h2, Or.inl ⟨rfl, rfl⟩⟩
      · have hgt : ij.2.val / 2 < ij.1.val / 2 := by omega
        refine ⟨(⟨ij.2.val / 2, by omega⟩, ⟨ij.1.val / 2, by omega⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, ?_, hnot⟩
        rw [mem_crossEdges_iff _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)]
        exact ⟨h1, h2, Or.inr ⟨rfl, rfl⟩⟩
    · rintro ⟨e, he, hij, hnot⟩
      have hp := (blockEdges_props e he).2.2.2.2 ij hij
      have hlt := (Finset.mem_filter.mp he).2
      refine ⟨hp.1, hp.2.1, ?_, hnot⟩
      rcases hp.2.2 with ⟨a, b⟩ | ⟨a, b⟩ <;> omega
  rw [h1, h2, Finset.card_biUnion]
  intro e1 h1 e2 h2 hne
  exact (crossEdges_pairwiseDisjoint n h1 h2 hne).mono
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)

private lemma omitCount_le (n : ℕ) (R : Fin n → Finset (Fin n)) :
    omitCount R ≤ 8 * (n / 2).choose 2 := by
  rw [omitCount_eq_sum_pairs]
  calc (pairSet (n / 2)).sum (fun e => ((crossEdges (n := n) e).filter (fun ij => ij.2 ∉ R ij.1)).card)
      ≤ (pairSet (n / 2)).sum (fun e => (crossEdges (n := n) e).card) :=
        Finset.sum_le_sum fun e _ => Finset.card_le_card (Finset.filter_subset _ _)
    _ = (pairSet (n / 2)).sum (fun _ => 8) :=
        Finset.sum_congr rfl fun e he => (blockEdges_props e he).2.2.2.1
    _ = 8 * (n / 2).choose 2 := by rw [Finset.sum_const, smul_eq_mul, card_pairSet, mul_comm]

private abbrev blockOk {n : ℕ} (R : Fin n → Finset (Fin n))
    (e : Fin (n / 2) × Fin (n / 2)) (b : Bool) : Prop :=
  ∀ ij ∈ blockEdges (n := n) e b, ij.2 ∈ R ij.1

private def pairCap {n : ℕ} (R : Fin n → Finset (Fin n)) (e : Fin (n / 2) × Fin (n / 2)) : ℕ :=
  (if blockOk R e false then 1 else 0) + (if blockOk R e true then 1 else 0)

private lemma pairCap_le_two {n : ℕ} (R : Fin n → Finset (Fin n)) (e : Fin (n / 2) × Fin (n / 2)) :
    pairCap R e ≤ 2 := by
  dsimp only [pairCap]; split_ifs <;> omega

private lemma four_mul_pairCap_add_omit_le {n : ℕ} (R : Fin n → Finset (Fin n))
    (e : Fin (n / 2) × Fin (n / 2)) (he : e ∈ pairSet (n / 2)) :
    4 * pairCap R e + ((crossEdges (n := n) e).filter (fun ij => ij.2 ∉ R ij.1)).card ≤ 8 := by
  have hp := blockEdges_props (n := n) e he
  dsimp only [crossEdges]
  rw [Finset.filter_union, Finset.card_union_of_disjoint
    (hp.1.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  have hpart : ∀ b : Bool,
      4 * (if blockOk R e b then 1 else 0) +
        ((blockEdges (n := n) e b).filter (fun ij => ij.2 ∉ R ij.1)).card ≤ 4 := by
    intro b
    have hcb : (blockEdges (n := n) e b).card = 4 := by cases b; exact hp.2.1; exact hp.2.2.1
    by_cases hok : blockOk R e b
    · rw [if_pos hok]
      have hempty : (blockEdges (n := n) e b).filter (fun ij => ij.2 ∉ R ij.1) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro ij hij hnot; exact hnot (hok ij hij)
      rw [hempty]; simp
    · rw [if_neg hok]
      have hle : ((blockEdges (n := n) e b).filter (fun ij => ij.2 ∉ R ij.1)).card ≤
          (blockEdges (n := n) e b).card := Finset.card_le_card (Finset.filter_subset _ _)
      omega
  have h0 := hpart false
  have h1 := hpart true
  dsimp only [pairCap]
  omega

private lemma four_mul_sum_pairCap_add_omit_le {n : ℕ} (R : Fin n → Finset (Fin n)) :
    4 * (pairSet (n / 2)).sum (pairCap R) + omitCount R ≤ 8 * (n / 2).choose 2 := by
  rw [omitCount_eq_sum_pairs, Finset.mul_sum, ← Finset.sum_add_distrib]
  calc (pairSet (n / 2)).sum (fun e => 4 * pairCap R e +
          ((crossEdges (n := n) e).filter (fun ij => ij.2 ∉ R ij.1)).card)
      ≤ (pairSet (n / 2)).sum (fun _ => 8) :=
        Finset.sum_le_sum fun e he => four_mul_pairCap_add_omit_le R e he
    _ = 8 * (n / 2).choose 2 := by rw [Finset.sum_const, smul_eq_mul, card_pairSet, mul_comm]

private def presc {n : ℕ} (H : Finset (Fin (n / 2) × Fin (n / 2)))
    (σ : Fin (n / 2) × Fin (n / 2) → Bool) (i : Fin n) : Finset (Fin n) :=
  insert i (Finset.univ.filter (fun j : Fin n => ∃ e ∈ H, (i, j) ∈ blockEdges (n := n) e (σ e)))

private lemma presc_self {n : ℕ} (H : Finset (Fin (n / 2) × Fin (n / 2)))
    (σ : Fin (n / 2) × Fin (n / 2) → Bool) (i : Fin n) : i ∈ presc H σ i :=
  Finset.mem_insert_self i _

private lemma presc_erase_sum {n : ℕ} (H : Finset (Fin (n / 2) × Fin (n / 2)))
    (hH : H ⊆ pairSet (n / 2)) (σ : Fin (n / 2) × Fin (n / 2) → Bool) :
    Finset.univ.sum (fun i : Fin n => ((presc H σ i).erase i).card) = 4 * H.card := by
  let Eset : Finset (Fin n × Fin n) := H.biUnion (fun e => blockEdges (n := n) e (σ e))
  have hno_diag : ∀ i : Fin n, (i, i) ∉ Eset := by
    intro i hi
    obtain ⟨e, heH, hij⟩ := Finset.mem_biUnion.mp hi
    have he := hH heH
    have hlt := (Finset.mem_filter.mp he).2
    have hcr : (i, i) ∈ crossEdges (n := n) e := by
      dsimp only [crossEdges]; cases hσ : σ e
      · rw [hσ] at hij; exact Finset.mem_union_left _ hij
      · rw [hσ] at hij; exact Finset.mem_union_right _ hij
    have hp := (blockEdges_props e he).2.2.2.2 (i, i) hcr
    dsimp only at hp
    rcases hp.2.2 with ⟨a, b⟩ | ⟨a, b⟩ <;> omega
  have h1 : Finset.univ.sum (fun i : Fin n => ((presc H σ i).erase i).card) = Eset.card := by
    have hfib : Eset.card = Finset.univ.sum (fun i : Fin n => (Eset.filter (fun ij => ij.1 = i)).card) := by
      rw [← Finset.card_biUnion]
      · congr 1; ext ij; simp
      · intro i1 _ i2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro ij h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hfib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have her : (presc H σ i).erase i =
        Finset.univ.filter (fun j : Fin n => ∃ e ∈ H, (i, j) ∈ blockEdges (n := n) e (σ e)) := by
      rw [presc, Finset.erase_insert]
      intro hm
      rw [Finset.mem_filter] at hm
      exact hno_diag i (Finset.mem_biUnion.mpr hm.2)
    rw [her]
    refine Finset.card_bij (fun j _ => (i, j)) ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter] at hj ⊢
      exact ⟨Finset.mem_biUnion.mpr hj.2, rfl⟩
    · intro j1 _ j2 _ h; exact (Prod.mk.inj h).2
    · intro ij hij
      rw [Finset.mem_filter] at hij
      rcases hij with ⟨hE, rfl⟩
      exact ⟨ij.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_biUnion.mp hE⟩, rfl⟩
  rw [h1]
  dsimp only [Eset]
  rw [Finset.card_biUnion]
  · calc H.sum (fun e => (blockEdges (n := n) e (σ e)).card)
        = H.sum (fun _ => 4) := Finset.sum_congr rfl fun e he => by
            have hp := blockEdges_props (n := n) e (hH he)
            cases σ e; exact hp.2.1; exact hp.2.2.1
      _ = 4 * H.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  · intro e1 h1 e2 h2 hne
    have hsub1 : blockEdges (n := n) e1 (σ e1) ⊆ crossEdges (n := n) e1 := by
      dsimp only [crossEdges]; cases σ e1
      · exact Finset.subset_union_left
      · exact Finset.subset_union_right
    have hsub2 : blockEdges (n := n) e2 (σ e2) ⊆ crossEdges (n := n) e2 := by
      dsimp only [crossEdges]; cases σ e2
      · exact Finset.subset_union_left
      · exact Finset.subset_union_right
    exact (crossEdges_pairwiseDisjoint n (hH h1) (hH h2) hne).mono hsub1 hsub2

private def compSet {n : ℕ} (σ : Fin (n / 2) × Fin (n / 2) → Bool) (i : Fin n) : Finset (Fin n) :=
  insert i (Finset.univ.filter (fun j : Fin n =>
    (∃ e ∈ pairSet (n / 2), (i, j) ∈ blockEdges (n := n) e (σ e)) ∨
    (i.val < 2 * (n / 2) ∧ i.val % 2 = 0 ∧ j.val = i.val + 1) ∨
    (i.val < 2 * (n / 2) ∧ i.val % 2 = 1 ∧ j.val = 2 * (n / 2)) ∨
    (i.val = 2 * (n / 2) ∧ j.val < 2 * (n / 2) ∧ j.val % 2 = 0)))

private lemma presc_subset_compSet {n : ℕ} (H : Finset (Fin (n / 2) × Fin (n / 2)))
    (hH : H ⊆ pairSet (n / 2)) (σ : Fin (n / 2) × Fin (n / 2) → Bool) (i : Fin n) :
    presc H σ i ⊆ compSet σ i := by
  intro j hj
  dsimp only [presc, compSet] at hj ⊢
  rcases Finset.mem_insert.mp hj with rfl | hj'
  · exact Finset.mem_insert_self _ _
  · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ?_⟩)
    obtain ⟨e, he, hij⟩ := (Finset.mem_filter.mp hj').2
    exact ⟨e, hH he, hij⟩

private lemma compSet_fits {n : ℕ} (σ : Fin (n / 2) × Fin (n / 2) → Bool) :
    ∀ i z : Fin n, i ≠ z → ∃ j ∈ compSet σ i, j ∈ compSet σ z ∧ (j = i ↔ j ≠ z) := by
  have hmem_self : ∀ x : Fin n, x ∈ compSet σ x := fun x => Finset.mem_insert_self x _
  have hpair_cover : ∀ (i z : Fin n), i ≠ z → (z ∈ compSet σ i ∨ i ∈ compSet σ z) →
      ∃ j ∈ compSet σ i, j ∈ compSet σ z ∧ (j = i ↔ j ≠ z) := by
    intro i z hne hor
    rcases hor with hz | hi
    · exact ⟨z, hz, hmem_self z, by simp [hne.symm]⟩
    · exact ⟨i, hmem_self i, hi, by simp [hne]⟩
  intro i z hne
  apply hpair_cover i z hne
  by_cases hi : i.val < 2 * (n / 2)
  · by_cases hz : z.val < 2 * (n / 2)
    · by_cases hsame : i.val / 2 = z.val / 2
      · by_cases hip : i.val % 2 = 0
        · left
          refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inl ?_)⟩)
          have hne_val : i.val ≠ z.val := fun h => hne (Fin.ext h)
          exact ⟨hi, hip, by omega⟩
        · right
          refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inl ?_)⟩)
          have hne_val : i.val ≠ z.val := fun h => hne (Fin.ext h)
          exact ⟨hz, by omega, by omega⟩
      · have hcross_dir : ∀ (a b : Fin n), a.val < 2 * (n / 2) → b.val < 2 * (n / 2) → a.val / 2 < b.val / 2 →
            (b ∈ compSet σ a ∨ a ∈ compSet σ b) := by
          intro a b ha hb hlt
          let p : Fin (n / 2) := ⟨a.val / 2, by omega⟩
          let q : Fin (n / 2) := ⟨b.val / 2, by omega⟩
          have hep : (p, q) ∈ pairSet (n / 2) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
          have ha_eq : a = evVtx p ∨ a = odVtx p := by
            by_cases h0 : a.val % 2 = 0
            · left; exact Fin.ext (by dsimp [evVtx, p]; omega)
            · right; exact Fin.ext (by dsimp [odVtx, p]; omega)
          have hb_eq : b = evVtx q ∨ b = odVtx q := by
            by_cases h0 : b.val % 2 = 0
            · left; exact Fin.ext (by dsimp [evVtx, q]; omega)
            · right; exact Fin.ext (by dsimp [odVtx, q]; omega)
          have hadd : ∀ (x y : Fin n), (x, y) ∈ blockEdges (n := n) (p, q) (σ (p, q)) →
              y ∈ compSet σ x := fun x y hxy =>
            Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨(p, q), hep, hxy⟩⟩)
          rcases ha_eq with ha' | ha' <;> rcases hb_eq with hb' | hb' <;> rw [ha', hb'] <;> cases hbσ : σ (p, q)
          · left; exact hadd _ _ (by simp [blockEdges, hbσ])
          · right; exact hadd _ _ (by simp [blockEdges, hbσ])
          · right; exact hadd _ _ (by simp [blockEdges, hbσ])
          · left; exact hadd _ _ (by simp [blockEdges, hbσ])
          · right; exact hadd _ _ (by simp [blockEdges, hbσ])
          · left; exact hadd _ _ (by simp [blockEdges, hbσ])
          · left; exact hadd _ _ (by simp [blockEdges, hbσ])
          · right; exact hadd _ _ (by simp [blockEdges, hbσ])
        by_cases hlt : i.val / 2 < z.val / 2
        · exact hcross_dir i z hi hz hlt
        · have hgt : z.val / 2 < i.val / 2 := by omega
          exact (hcross_dir z i hz hi hgt).symm
    · have hzeq : z.val = 2 * (n / 2) := by have := z.isLt; omega
      by_cases hip : i.val % 2 = 0
      · right
        exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Or.inr (Or.inr (Or.inr ⟨hzeq, hi, hip⟩))⟩)
      · left
        exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Or.inr (Or.inr (Or.inl ⟨hi, by omega, hzeq⟩))⟩)
  · have hieq : i.val = 2 * (n / 2) := by have := i.isLt; omega
    have hz : z.val < 2 * (n / 2) := by
      have hne_val : i.val ≠ z.val := fun h => hne (Fin.ext h)
      have := z.isLt; omega
    by_cases hzp : z.val % 2 = 0
    · left
      exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Or.inr (Or.inr (Or.inr ⟨hieq, hz, hzp⟩))⟩)
    · right
      exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Or.inr (Or.inr (Or.inl ⟨hz, by omega, hieq⟩))⟩)

private lemma blockEdges_mem_cross {n : ℕ} (e : Fin (n / 2) × Fin (n / 2)) (b : Bool)
    (ij : Fin n × Fin n) (h : ij ∈ blockEdges (n := n) e b) : ij ∈ crossEdges (n := n) e := by
  dsimp only [crossEdges]
  cases b
  · exact Finset.mem_union_left _ h
  · exact Finset.mem_union_right _ h

private lemma compSet_card_le {n : ℕ} (σ : Fin (n / 2) × Fin (n / 2) → Bool) (i : Fin n) :
    (compSet σ i).card ≤ n / 2 + 1 := by
  have huniq : ∀ (q : Fin (n / 2)),
      (Finset.univ.filter (fun j : Fin n =>
        j.val < 2 * (n / 2) ∧ j.val / 2 = q.val ∧
        ∃ e ∈ pairSet (n / 2), (i, j) ∈ blockEdges (n := n) e (σ e))).card ≤ 1 := by
    intro q
    rw [Finset.card_le_one]
    intro j1 h1 j2 h2
    obtain ⟨hj1_lt, hj1_d, e1, he1, hm1⟩ := (Finset.mem_filter.mp h1).2
    obtain ⟨hj2_lt, hj2_d, e2, he2, hm2⟩ := (Finset.mem_filter.mp h2).2
    have hcr1 := blockEdges_mem_cross e1 (σ e1) (i, j1) hm1
    have hcr2 := blockEdges_mem_cross e2 (σ e2) (i, j2) hm2
    have hp1 := (blockEdges_props e1 he1).2.2.2.2 (i, j1) hcr1
    have hp2 := (blockEdges_props e2 he2).2.2.2.2 (i, j2) hcr2
    dsimp only at hp1 hp2
    have hl1 := (Finset.mem_filter.mp he1).2
    have hl2 := (Finset.mem_filter.mp he2).2
    have heeq : e1 = e2 := by
      apply Prod.ext <;> apply Fin.ext <;>
        rcases hp1.2.2 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases hp2.2.2 with ⟨a2, b2⟩ | ⟨a2, b2⟩ <;> omega
    subst heeq
    dsimp only [blockEdges] at hm1 hm2
    have hne_ev_ev : evVtx (n := n) e1.1 ≠ evVtx e1.2 := by intro h; have := congrArg Fin.val h; simp [evVtx] at this; omega
    have hne_ev_od1 : evVtx (n := n) e1.1 ≠ odVtx e1.1 := by intro h; have := congrArg Fin.val h; simp [evVtx, odVtx] at this
    have hne_ev_od2 : evVtx (n := n) e1.1 ≠ odVtx e1.2 := by intro h; have := congrArg Fin.val h; simp [evVtx, odVtx] at this; omega
    have hne_od_ev : odVtx (n := n) e1.1 ≠ evVtx e1.2 := by intro h; have := congrArg Fin.val h; simp [evVtx, odVtx] at this; omega
    have hne_od_od : odVtx (n := n) e1.1 ≠ odVtx e1.2 := by intro h; have := congrArg Fin.val h; simp [odVtx] at this; omega
    have hne_ev2_od2 : evVtx (n := n) e1.2 ≠ odVtx e1.2 := by intro h; have := congrArg Fin.val h; simp [evVtx, odVtx] at this
    cases hσ : σ e1
    · rw [hσ] at hm1 hm2
      simp only [ite_true, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm1 hm2
      rcases hm1 with ⟨ha1, rfl⟩ | ⟨ha1, rfl⟩ | ⟨ha1, rfl⟩ | ⟨ha1, rfl⟩ <;>
        rcases hm2 with ⟨ha2, rfl⟩ | ⟨ha2, rfl⟩ | ⟨ha2, rfl⟩ | ⟨ha2, rfl⟩ <;>
        first
        | rfl
        | exact absurd (ha1.symm.trans ha2) hne_ev_od1
        | exact absurd (ha2.symm.trans ha1) hne_ev_od1
        | exact absurd (ha1.symm.trans ha2) hne_ev_ev
        | exact absurd (ha2.symm.trans ha1) hne_ev_ev
        | exact absurd (ha1.symm.trans ha2) hne_ev_od2
        | exact absurd (ha2.symm.trans ha1) hne_ev_od2
        | exact absurd (ha1.symm.trans ha2) hne_od_ev
        | exact absurd (ha2.symm.trans ha1) hne_od_ev
        | exact absurd (ha1.symm.trans ha2) hne_od_od
        | exact absurd (ha2.symm.trans ha1) hne_od_od
        | exact absurd (ha1.symm.trans ha2) hne_ev2_od2
        | exact absurd (ha2.symm.trans ha1) hne_ev2_od2
    · rw [hσ] at hm1 hm2
      simp only [Bool.true_eq_false, ite_false, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm1 hm2
      rcases hm1 with ⟨ha1, rfl⟩ | ⟨ha1, rfl⟩ | ⟨ha1, rfl⟩ | ⟨ha1, rfl⟩ <;>
        rcases hm2 with ⟨ha2, rfl⟩ | ⟨ha2, rfl⟩ | ⟨ha2, rfl⟩ | ⟨ha2, rfl⟩ <;>
        first
        | rfl
        | exact absurd (ha1.symm.trans ha2) hne_ev_od1
        | exact absurd (ha2.symm.trans ha1) hne_ev_od1
        | exact absurd (ha1.symm.trans ha2) hne_ev_ev
        | exact absurd (ha2.symm.trans ha1) hne_ev_ev
        | exact absurd (ha1.symm.trans ha2) hne_ev_od2
        | exact absurd (ha2.symm.trans ha1) hne_ev_od2
        | exact absurd (ha1.symm.trans ha2) hne_od_ev
        | exact absurd (ha2.symm.trans ha1) hne_od_ev
        | exact absurd (ha1.symm.trans ha2) hne_od_od
        | exact absurd (ha2.symm.trans ha1) hne_od_od
        | exact absurd (ha1.symm.trans ha2) hne_ev2_od2
        | exact absurd (ha2.symm.trans ha1) hne_ev2_od2
  by_cases hi : i.val < 2 * (n / 2)
  · let p : Fin (n / 2) := ⟨i.val / 2, by omega⟩
    let Fcross : Finset (Fin n) :=
      Finset.univ.filter (fun j : Fin n => ∃ e ∈ pairSet (n / 2), (i, j) ∈ blockEdges (n := n) e (σ e))
    have hFcross_le : Fcross.card ≤ n / 2 - 1 := by
      have hsub : Fcross ⊆ ((Finset.univ : Finset (Fin (n / 2))).erase p).biUnion (fun q =>
          Finset.univ.filter (fun j : Fin n =>
            j.val < 2 * (n / 2) ∧ j.val / 2 = q.val ∧
            ∃ e ∈ pairSet (n / 2), (i, j) ∈ blockEdges (n := n) e (σ e))) := by
        intro j hj
        obtain ⟨e, he, hm⟩ := (Finset.mem_filter.mp hj).2
        have hcr := blockEdges_mem_cross e (σ e) (i, j) hm
        have hp := (blockEdges_props e he).2.2.2.2 (i, j) hcr
        dsimp only at hp
        have hlt := (Finset.mem_filter.mp he).2
        let q : Fin (n / 2) := ⟨j.val / 2, by omega⟩
        have hqp : q ≠ p := by
          intro heq
          have hv : j.val / 2 = i.val / 2 := congrArg Fin.val heq
          rcases hp.2.2 with ⟨a, b⟩ | ⟨a, b⟩ <;> omega
        exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_erase.mpr ⟨hqp, Finset.mem_univ q⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, hp.2.1, rfl, e, he, hm⟩⟩
      calc Fcross.card
          ≤ (((Finset.univ : Finset (Fin (n / 2))).erase p).biUnion _).card := Finset.card_le_card hsub
        _ ≤ ((Finset.univ : Finset (Fin (n / 2))).erase p).sum (fun q =>
              (Finset.univ.filter (fun j : Fin n =>
                j.val < 2 * (n / 2) ∧ j.val / 2 = q.val ∧
                ∃ e ∈ pairSet (n / 2), (i, j) ∈ blockEdges (n := n) e (σ e))).card) :=
            Finset.card_biUnion_le
        _ ≤ ((Finset.univ : Finset (Fin (n / 2))).erase p).sum (fun _ => 1) :=
            Finset.sum_le_sum fun q _ => huniq q
        _ = n / 2 - 1 := by simp [Finset.card_erase_of_mem]
    let Fextra : Finset (Fin n) :=
      Finset.univ.filter (fun j : Fin n =>
        (i.val < 2 * (n / 2) ∧ i.val % 2 = 0 ∧ j.val = i.val + 1) ∨
        (i.val < 2 * (n / 2) ∧ i.val % 2 = 1 ∧ j.val = 2 * (n / 2)))
    have hFextra_le : Fextra.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro j1 h1 j2 h2
      have hm1 := (Finset.mem_filter.mp h1).2
      have hm2 := (Finset.mem_filter.mp h2).2
      apply Fin.ext
      rcases hm1 with ⟨_, a1, b1⟩ | ⟨_, a1, b1⟩ <;> rcases hm2 with ⟨_, a2, b2⟩ | ⟨_, a2, b2⟩ <;> omega
    have hsub_all : compSet σ i ⊆ insert i (Fcross ∪ Fextra) := by
      intro j hj
      dsimp only [compSet] at hj
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem ?_
        rcases (Finset.mem_filter.mp hj').2 with h1 | h2 | h3 | h4
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h2⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h3⟩)
        · omega
    have hm1 : 1 ≤ n / 2 := by omega
    calc (compSet σ i).card
        ≤ (insert i (Fcross ∪ Fextra)).card := Finset.card_le_card hsub_all
      _ ≤ (Fcross ∪ Fextra).card + 1 := Finset.card_insert_le _ _
      _ ≤ Fcross.card + Fextra.card + 1 := by linarith [Finset.card_union_le Fcross Fextra]
      _ ≤ (n / 2 - 1) + 1 + 1 := by omega
      _ = n / 2 + 1 := by omega
  · have hieq : i.val = 2 * (n / 2) := by have := i.isLt; omega
    have hsub : compSet σ i ⊆ insert i (Finset.univ.image (evVtx (n := n))) := by
      intro j hj
      dsimp only [compSet] at hj
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem ?_
        rcases (Finset.mem_filter.mp hj').2 with ⟨e, he, hm⟩ | h2 | h3 | ⟨_, hjlt, hj0⟩
        · exfalso
          have hcr := blockEdges_mem_cross e (σ e) (i, j) hm
          have hp := (blockEdges_props e he).2.2.2.2 (i, j) hcr
          dsimp only at hp
          omega
        · omega
        · omega
        · exact Finset.mem_image.mpr ⟨⟨j.val / 2, by omega⟩, Finset.mem_univ _,
            Fin.ext (by dsimp [evVtx]; omega)⟩
    calc (compSet σ i).card
        ≤ (insert i (Finset.univ.image (evVtx (n := n)))).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ.image (evVtx (n := n))).card + 1 := Finset.card_insert_le _ _
      _ ≤ (Finset.univ : Finset (Fin (n / 2))).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ = n / 2 + 1 := by simp

-- =====================================================================
-- Section 6: Part A (Probabilistic Selection of Prescription)
-- =====================================================================

private abbrev compat {n : ℕ} (H : Finset (Fin (n / 2) × Fin (n / 2)))
    (σ : Fin (n / 2) × Fin (n / 2) → Bool) (R : Fin n → Finset (Fin n)) : Prop :=
  ∀ e ∈ H, blockOk R e (σ e)

private abbrev OmegaElem (n : ℕ) :=
  Finset (Fin (n / 2) × Fin (n / 2)) × (Fin (n / 2) × Fin (n / 2) → Bool)

private def omegaSet (n k : ℕ) : Finset (OmegaElem n) :=
  (pairSet (n / 2)).powersetCard k ×ˢ (Finset.univ : Finset (Fin (n / 2) × Fin (n / 2) → Bool))

private lemma compat_of_presc_subset {n : ℕ} (H : Finset (Fin (n / 2) × Fin (n / 2)))
    (σ : Fin (n / 2) × Fin (n / 2) → Bool) (R : Fin n → Finset (Fin n))
    (hsub : ∀ i : Fin n, presc H σ i ⊆ R i) : compat H σ R := by
  intro e he ij hij
  have hmem : ij.2 ∈ presc H σ ij.1 :=
    Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, hij⟩)
  exact hsub ij.1 hmem

private lemma card_compat_eq {n k : ℕ} (hk : k ≤ (n / 2).choose 2)
    (R : Fin n → Finset (Fin n)) :
    ((omegaSet n k).filter (fun ω : OmegaElem n => compat ω.1 ω.2 R)).card =
      2 ^ ((n / 2) * (n / 2) - k) * elemSym (pairSet (n / 2)) k (pairCap R) := by
  have hkm2 : k ≤ (n / 2) * (n / 2) := by
    have h1 : (n / 2).choose 2 ≤ (n / 2) * (n / 2) := by
      have h2 := Nat.choose_two_right (n / 2)
      rw [h2]
      exact le_trans (Nat.div_le_self _ 2) (Nat.mul_le_mul_left (n / 2) (Nat.sub_le (n / 2) 1))
    exact le_trans hk h1
  have hfiber : ((omegaSet n k).filter (fun ω : OmegaElem n => compat ω.1 ω.2 R)).card =
      ((pairSet (n / 2)).powersetCard k).sum (fun H =>
        ((Finset.univ : Finset (Fin (n / 2) × Fin (n / 2) → Bool)).filter (fun σ => compat H σ R)).card) := by
    dsimp only [omegaSet]
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun H _ => ?_
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  dsimp only [elemSym]
  rw [hfiber, Finset.mul_sum]
  refine Finset.sum_congr rfl fun H hH => ?_
  have hHcard : H.card = k := (Finset.mem_powersetCard.mp hH).2
  have hprod : ((Finset.univ : Finset (Fin (n / 2) × Fin (n / 2) → Bool)).filter (fun σ => compat H σ R)).card =
      (Finset.univ : Finset (Fin (n / 2) × Fin (n / 2) → Bool)).sum (fun σ =>
        (Finset.univ : Finset (Fin (n / 2) × Fin (n / 2))).prod (fun e =>
          if e ∈ H then (if blockOk R e (σ e) then 1 else 0) else 1)) := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases hc : compat H σ R
    · rw [if_pos hc]
      symm
      refine Finset.prod_eq_one fun e _ => ?_
      by_cases he : e ∈ H
      · rw [if_pos he, if_pos (hc e he)]
      · rw [if_neg he]
    · rw [if_neg hc]
      dsimp only [compat] at hc
      push_neg at hc
      obtain ⟨e, he, hnot⟩ := hc
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ e) ?_
      rw [if_pos he, if_neg hnot]
  rw [hprod]
  have hswap := (Fintype.prod_sum (fun (e : Fin (n / 2) × Fin (n / 2)) (b : Bool) =>
    if e ∈ H then (if blockOk R e b then (1 : ℕ) else 0) else 1)).symm
  rw [hswap]
  have hterm : ∀ e : Fin (n / 2) × Fin (n / 2),
      (∑ b : Bool, if e ∈ H then (if blockOk R e b then (1 : ℕ) else 0) else 1) =
        if e ∈ H then pairCap R e else 2 := by
    intro e
    by_cases he : e ∈ H
    · simp only [he, ite_true, Fintype.sum_bool, pairCap]; omega
    · simp only [he, ite_false, Fintype.sum_bool]
  simp_rw [hterm]
  rw [Finset.prod_ite]
  have hf1 : (Finset.univ : Finset (Fin (n / 2) × Fin (n / 2))).filter (fun e => e ∈ H) = H := by
    ext e; simp
  have hf2 : ((Finset.univ : Finset (Fin (n / 2) × Fin (n / 2))).filter (fun e => e ∉ H)).card = (n / 2) * (n / 2) - k := by
    have hdisj : Disjoint H ((Finset.univ : Finset (Fin (n / 2) × Fin (n / 2))).filter (fun e => e ∉ H)) := by
      rw [Finset.disjoint_left]; intro e he hm; exact (Finset.mem_filter.mp hm).2 he
    have hun : H ∪ (Finset.univ : Finset (Fin (n / 2) × Fin (n / 2))).filter (fun e => e ∉ H) = Finset.univ := by
      ext e; simp [em]
    have hcard := Finset.card_union_of_disjoint hdisj
    rw [hun, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hHcard] at hcard
    omega
  rw [hf1, Finset.prod_const, hf2, mul_comm]

private abbrev CircuitTuple (n s : ℕ) :=
  (Fin s → Fin (2 * n + s) × Fin (2 * n + s)) × (Fin n → Fin (2 * n + s))

private def gatesOfTuple {n s : ℕ} (t : CircuitTuple n s) : List Gate :=
  List.ofFn (fun j : Fin s => ⟨GateOp.or, [(t.1 j).1.val, (t.1 j).2.val]⟩)

private def rowOfTuple {n s : ℕ} (t : CircuitTuple n s) (i : Fin n) : Finset (Fin n) :=
  let supp := suppFrom (gatesOfTuple t) (initSupp n)
  Finset.univ.filter (fun j : Fin n => targetWire i j ∈ supp.getD (t.2 i).val ∅)

private lemma exists_tuple_of_makes {n : ℕ} (M : Bool → Fin n → Finset (Fin n)) (C : Circuit)
    (hRB : PEqualNP.MetaComplexity.NestedCover.ReadsBack (2 * n) C)
    (hOR2 : ∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2)
    (hwire : ∀ b i, ∃ w < 2 * n + C.size, ∀ l : Fin (2 * n),
      (C.wires (List.ofFn (fun z : Fin (2 * n) => decide (z = l)))).getD w false =
        decide (∃ j ∈ M b i, l.val = 2 * j.val + (if j = i then 1 else 0))) :
    ∃ t : CircuitTuple n C.size, rowOfTuple t = M false := by
  have hgood := or2Good_of_makes C hRB hOR2
  have hgate_pair : ∀ j : Fin C.size, ∃ p : Fin (2 * n + C.size) × Fin (2 * n + C.size),
      C.gates[j.val]'j.isLt = ⟨GateOp.or, [p.1.val, p.2.val]⟩ := by
    intro j
    have hgj := hgood j.val j.isLt
    have hget : C.gates.getD j.val ⟨GateOp.or, []⟩ = C.gates[j.val]'j.isLt := by
      simp [List.getD, List.getElem?_eq_getElem j.isLt]
    rw [hget] at hgj
    obtain ⟨hop, hilen, hin⟩ := hgj
    cases h0 : C.gates[j.val]'j.isLt with
    | mk op ins =>
      simp only [h0] at hop hilen hin
      subst hop
      cases ins with
      | nil => simp at hilen
      | cons u tl =>
        cases tl with
        | nil => simp at hilen
        | cons v tl2 =>
          cases tl2 with
          | nil =>
            have hu : u < 2 * n + C.size := lt_trans (hin u (by simp)) (by omega)
            have hv : v < 2 * n + C.size := lt_trans (hin v (by simp)) (by omega)
            exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), rfl⟩
          | cons _ _ => simp at hilen
  choose f1 hf1 using hgate_pair
  have hrow_w : ∀ i : Fin n, ∃ w : Fin (2 * n + C.size),
      (suppFrom C.gates (initSupp n)).getD w.val ∅ = targetSet i (M false i) := by
    intro i
    obtain ⟨w, hw, hev⟩ := hwire false i
    refine ⟨⟨w, hw⟩, ?_⟩
    ext l
    have h1 := wiresFrom_unit_eq_supp C.gates hgood l w hw
    have h2 := hev l
    change (wiresFrom C.gates (List.ofFn (fun z : Fin (2 * n) => decide (z = l)))).getD w false = _ at h2
    rw [h1] at h2
    rw [mem_targetSet_iff]
    constructor
    · intro hl
      have ht := decide_eq_true hl
      rw [ht] at h2
      exact of_decide_eq_true h2.symm
    · intro hr
      have ht := decide_eq_true hr
      rw [ht] at h2
      exact of_decide_eq_true h2
  choose f2 hf2 using hrow_w
  refine ⟨(f1, f2), ?_⟩
  have hgs_eq : gatesOfTuple (f1, f2) = C.gates := by
    apply List.ext_getElem
    · simp [gatesOfTuple]; rfl
    · intro j hj1 hj2
      simp only [gatesOfTuple, List.getElem_ofFn]
      exact (hf1 ⟨j, hj2⟩).symm
  funext i
  ext j
  dsimp only [rowOfTuple]
  rw [hgs_eq, hf2 i]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, targetSet, Finset.mem_image]
  constructor
  · rintro ⟨j', hj', heq⟩
    have := targetWire_injective i heq
    rwa [← this]
  · intro hj
    exact ⟨j, hj, rfl⟩

private lemma card_circuitTuple (n s : ℕ) :
    Fintype.card (CircuitTuple n s) = (2 * n + s) ^ (2 * s + n) := by
  simp only [CircuitTuple, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  rw [pow_add, pow_mul, pow_two]

private lemma exists_good_prescription (n h k : ℕ) (hh : 2 ≤ h) (hhi : n < 2 ^ (h + 1))
    (hk : k ≤ (n / 2).choose 2) :
    ∃ H ∈ (pairSet (n / 2)).powersetCard k,
      ∃ σ : Fin (n / 2) × Fin (n / 2) → Bool,
        ∀ s < (n / 2).choose 2,
          ∀ t : CircuitTuple n s,
            compat H σ (rowOfTuple t) →
            k * omitCount (rowOfTuple t) ≤
              8 * (n / 2).choose 2 * (2 * (h + 2) * (2 * s + n) + s + 2) := by
  set E := (n / 2).choose 2
  set Ω := omegaSet n k
  have hΩ_card : Ω.card = E.choose k * 2 ^ ((n / 2) * (n / 2)) := by
    dsimp only [Ω, omegaSet, E]
    rw [Finset.card_product, Finset.card_powersetCard, card_pairSet, Finset.card_univ,
      Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  have hkm2 : k ≤ (n / 2) * (n / 2) := by
    have h1 : E ≤ (n / 2) * (n / 2) := by
      dsimp only [E]; rw [Nat.choose_two_right]
      exact le_trans (Nat.div_le_self _ 2) (Nat.mul_le_mul_left (n / 2) (Nat.sub_le (n / 2) 1))
    exact le_trans hk h1
  let B : ℕ → ℕ := fun s => 2 * (h + 2) * (2 * s + n) + s + 2
  let Bad : ∀ s : ℕ, Finset (CircuitTuple n s) := fun s =>
    Finset.univ.filter (fun t => 8 * E * B s < k * omitCount (rowOfTuple t))
  have hE_le : E < 2 ^ (2 * h) := by
    have hm_le : n / 2 < 2 ^ h := by
      have hp : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [pow_succ]; ring
      omega
    have h1 : E ≤ (n / 2) * (n / 2) := by
      dsimp only [E]; rw [Nat.choose_two_right]
      exact le_trans (Nat.div_le_self _ 2) (Nat.mul_le_mul_left (n / 2) (Nat.sub_le (n / 2) 1))
    calc E ≤ (n / 2) * (n / 2) := h1
      _ < 2 ^ h * 2 ^ h := Nat.mul_lt_mul'' hm_le hm_le
      _ = 2 ^ (2 * h) := by rw [← pow_add]; congr 1; omega
  have hper_s : ∀ s ∈ Finset.range E,
      2 ^ (s + 2) * (Bad s).sum (fun t => (Ω.filter (fun ω : OmegaElem n => compat ω.1 ω.2 (rowOfTuple t))).card) ≤
        Ω.card := by
    intro s hs
    have hsE : s < E := Finset.mem_range.mp hs
    have h2ns : 2 * n + s ≤ 2 ^ (2 * (h + 2)) := by
      have h2n : 2 * n < 2 ^ (h + 2) := by
        have hp : 2 ^ (h + 2) = 2 * 2 ^ (h + 1) := by rw [pow_succ]; ring
        omega
      have h1 : 2 ^ (h + 2) ≤ 2 ^ (2 * h) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : 2 * 2 ^ (2 * h) ≤ 2 ^ (2 * (h + 2)) := by
        have hp : 2 ^ (2 * (h + 2)) = 16 * 2 ^ (2 * h) := by
          have : 2 * (h + 2) = 2 * h + 4 := by omega
          rw [this, pow_add]; ring
        omega
      omega
    have hBad_card : (Bad s).card ≤ 2 ^ (2 * (h + 2) * (2 * s + n)) := by
      calc (Bad s).card ≤ (Finset.univ : Finset (CircuitTuple n s)).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
        _ = (2 * n + s) ^ (2 * s + n) := by rw [Finset.card_univ, card_circuitTuple]
        _ ≤ (2 ^ (2 * (h + 2))) ^ (2 * s + n) := Nat.pow_le_pow_left h2ns _
        _ = 2 ^ (2 * (h + 2) * (2 * s + n)) := (pow_mul ..).symm
    have hper_t : ∀ t ∈ Bad s,
        2 ^ (B s) * (Ω.filter (fun ω : OmegaElem n => compat ω.1 ω.2 (rowOfTuple t))).card ≤ Ω.card := by
      intro t ht
      have hlt_ku : 8 * E * B s < k * omitCount (rowOfTuple t) := (Finset.mem_filter.mp ht).2
      have hEpos : 1 ≤ E := by
        by_contra hE0
        have : E = 0 := by omega
        omega
      set R := rowOfTuple t
      set S := (pairSet (n / 2)).sum (pairCap R)
      have h4S : 4 * S + omitCount R ≤ 8 * E := four_mul_sum_pairCap_add_omit_le R
      have hS_le : S ≤ 2 * E := by omega
      set d := 2 * E - S
      have hd_le : d ≤ 2 * E := Nat.sub_le _ _
      have hu_le : omitCount R ≤ 4 * d := by omega
      have hqB : (2 * E) * B s < k * d := by
        have h1 : 4 * ((2 * E) * B s) < 4 * (k * d) := by
          calc 4 * ((2 * E) * B s) = 8 * E * B s := by ring
            _ < k * omitCount R := hlt_ku
            _ ≤ k * (4 * d) := Nat.mul_le_mul_left k hu_le
            _ = 4 * (k * d) := by ring
        omega
      have hexp : 2 ^ (B s) * S ^ k < (2 * E) ^ k := by
        have hSeq : S = 2 * E - d := by omega
        rw [hSeq]
        exact pow2_mul_sub_pow_k_lt (2 * E) d k (B s) (by omega) hd_le hqB
      have helem : elemSym (pairSet (n / 2)) k (pairCap R) * E ^ k ≤ E.choose k * S ^ k := by
        have hbase := elemSym_bound_two (pairSet (n / 2)) k (by rw [card_pairSet]; exact hk)
          ((pairSet (n / 2)).filter (fun e => pairCap R e = 2)).card (pairCap R)
          (fun e _ => pairCap_le_two R e) rfl
        rwa [card_pairSet] at hbase
      have hcc := card_compat_eq (n := n) hk R
      have hmul_pos : 0 < (2 * E) ^ k := Nat.pow_pos (by omega)
      have hpow_m : 2 ^ ((n / 2) * (n / 2) - k) * 2 ^ k = 2 ^ ((n / 2) * (n / 2)) := by
        rw [← pow_add, Nat.sub_add_cancel hkm2]
      have hbig : 2 ^ (B s) * (Ω.filter (fun ω : OmegaElem n => compat ω.1 ω.2 R)).card * (2 * E) ^ k ≤
          Ω.card * (2 * E) ^ k := by
        rw [hcc, hΩ_card]
        calc 2 ^ (B s) * (2 ^ ((n / 2) * (n / 2) - k) * elemSym (pairSet (n / 2)) k (pairCap R)) * (2 * E) ^ k
            = 2 ^ (B s) * (2 ^ ((n / 2) * (n / 2) - k) * 2 ^ k) * (elemSym (pairSet (n / 2)) k (pairCap R) * E ^ k) := by
                rw [mul_pow]; ring
          _ = 2 ^ (B s) * 2 ^ ((n / 2) * (n / 2)) * (elemSym (pairSet (n / 2)) k (pairCap R) * E ^ k) := by rw [hpow_m]
          _ ≤ 2 ^ (B s) * 2 ^ ((n / 2) * (n / 2)) * (E.choose k * S ^ k) := Nat.mul_le_mul_left _ helem
          _ = E.choose k * 2 ^ ((n / 2) * (n / 2)) * (2 ^ (B s) * S ^ k) := by ring
          _ ≤ E.choose k * 2 ^ ((n / 2) * (n / 2)) * (2 * E) ^ k := Nat.mul_le_mul_left _ (le_of_lt hexp)
      exact Nat.le_of_mul_le_mul_right hbig hmul_pos
    have hsplitB : 2 ^ (B s) = 2 ^ (2 * (h + 2) * (2 * s + n)) * 2 ^ (s + 2) := by
      dsimp only [B]
      have : 2 * (h + 2) * (2 * s + n) + s + 2 = 2 * (h + 2) * (2 * s + n) + (s + 2) := by omega
      rw [this, pow_add]
    have hsum_bd : 2 ^ (2 * (h + 2) * (2 * s + n)) *
        (2 ^ (s + 2) * (Bad s).sum (fun t => (Ω.filter (fun ω : OmegaElem n => compat ω.1 ω.2 (rowOfTuple t))).card)) ≤
        2 ^ (2 * (h + 2) * (2 * s + n)) * Ω.card := by
      calc 2 ^ (2 * (h + 2) * (2 * s + n)) *
            (2 ^ (s + 2) * (Bad s).sum (fun t => (Ω.filter (fun ω : OmegaElem n => compat ω.1 ω.2 (rowOfTuple t))).card))
          = (Bad s).sum (fun t => 2 ^ (B s) * (Ω.filter (fun ω : OmegaElem n => compat ω.1 ω.2 (rowOfTuple t))).card) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun t _ => by rw [hsplitB]; ring
        _ ≤ (Bad s).sum (fun _ => Ω.card) := Finset.sum_le_sum hper_t
        _ = (Bad s).card * Ω.card := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ 2 ^ (2 * (h + 2) * (2 * s + n)) * Ω.card := Nat.mul_le_mul_right _ hBad_card
    exact Nat.le_of_mul_le_mul_left hsum_bd (by positivity)
  have hΩ_pos : 0 < Ω.card := by
    rw [hΩ_card]
    exact Nat.mul_pos (Nat.choose_pos hk) (by positivity)
  have htotal : (Finset.range E).sum (fun s =>
      (Bad s).sum (fun t => (Ω.filter (fun ω : OmegaElem n => compat ω.1 ω.2 (rowOfTuple t))).card)) < Ω.card := by
    have hmul : 2 ^ (E + 2) * (Finset.range E).sum (fun s =>
        (Bad s).sum (fun t => (Ω.filter (fun ω : OmegaElem n => compat ω.1 ω.2 (rowOfTuple t))).card)) <
        2 ^ (E + 2) * Ω.card := by
      calc 2 ^ (E + 2) * (Finset.range E).sum (fun s =>
              (Bad s).sum (fun t => (Ω.filter (fun ω : OmegaElem n => compat ω.1 ω.2 (rowOfTuple t))).card))
          = (Finset.range E).sum (fun s => 2 ^ (E - s) *
              (2 ^ (s + 2) * (Bad s).sum (fun t => (Ω.filter (fun ω : OmegaElem n => compat ω.1 ω.2 (rowOfTuple t))).card))) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun s hs => ?_
              have hsE := Finset.mem_range.mp hs
              rw [← mul_assoc, ← pow_add]; congr 2; omega
        _ ≤ (Finset.range E).sum (fun s => 2 ^ (E - s) * Ω.card) :=
              Finset.sum_le_sum fun s hs => Nat.mul_le_mul_left _ (hper_s s hs)
        _ = ((Finset.range E).sum (fun s => 2 ^ (E - s))) * Ω.card := (Finset.sum_mul ..).symm
        _ < 2 ^ (E + 2) * Ω.card := Nat.mul_lt_mul_of_pos_right (sum_pow2_shift E) hΩ_pos
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hswap : Ω.sum (fun ω : OmegaElem n => (Finset.range E).sum (fun s =>
      ((Bad s).filter (fun t => compat ω.1 ω.2 (rowOfTuple t))).card)) =
      (Finset.range E).sum (fun s =>
        (Bad s).sum (fun t => (Ω.filter (fun ω : OmegaElem n => compat ω.1 ω.2 (rowOfTuple t))).card)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    have h1 : ∀ ω ∈ Ω, ((Bad s).filter (fun t => compat ω.1 ω.2 (rowOfTuple t))).card =
        (Bad s).sum (fun t => if compat ω.1 ω.2 (rowOfTuple t) then 1 else 0) := fun ω _ => by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [← hswap] at htotal
  have hex : ∃ ω ∈ Ω, (Finset.range E).sum (fun s =>
      ((Bad s).filter (fun t => compat ω.1 ω.2 (rowOfTuple t))).card) = 0 := by
    by_contra hall
    push_neg at hall
    have hge : Ω.card ≤ Ω.sum (fun ω : OmegaElem n => (Finset.range E).sum (fun s =>
        ((Bad s).filter (fun t => compat ω.1 ω.2 (rowOfTuple t))).card)) := by
      calc Ω.card = Ω.sum (fun _ => 1) := by simp
        _ ≤ _ := Finset.sum_le_sum fun ω hω => Nat.pos_of_ne_zero (hall ω hω)
    omega
  obtain ⟨⟨H, σ⟩, hω, hzero⟩ := hex
  have hH : H ∈ (pairSet (n / 2)).powersetCard k := (Finset.mem_product.mp hω).1
  refine ⟨H, hH, σ, fun s hsE t hcomp => ?_⟩
  have hsz : ((Bad s).filter (fun t' => compat H σ (rowOfTuple t'))).card = 0 :=
    (Finset.sum_eq_zero_iff.mp hzero) s (Finset.mem_range.mpr hsE)
  by_contra hgt
  push_neg at hgt
  have hmem : t ∈ (Bad s).filter (fun t' => compat H σ (rowOfTuple t')) :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ t, hgt⟩, hcomp⟩
  have hpos := Finset.card_pos.mpr ⟨t, hmem⟩
  omega

-- =====================================================================
-- Section 7: Core Theorem Assembly
-- =====================================================================

private lemma L_lib_1880_core (n h k : ℕ) (hh : 2 ≤ h) (hhi : n < 2 ^ (h + 1))
    (hk : k ≤ (n / 2).choose 2) :
    let E := (n / 2).choose 2
    ∃ P : Fin n → Finset (Fin n), (∀ i, i ∈ P i) ∧
      Finset.univ.sum (fun i : Fin n => ((P i).erase i).card) = 4 * k ∧
      (∃ A : Fin n → Finset (Fin n), (∀ i, P i ⊆ A i) ∧
        (∀ i z, i ≠ z → ∃ j ∈ A i, j ∈ A z ∧ (j = i ↔ j ≠ z)) ∧
        ∃ C : Circuit,
          (PEqualNP.MetaComplexity.NestedCover.ReadsBack (2 * n) C ∧
            (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
            ∀ b : Bool, ∀ i : Fin n, ∃ w < 2 * n + C.size, ∀ l : Fin (2 * n),
              (C.wires (List.ofFn (fun z : Fin (2 * n) => decide (z = l)))).getD w false =
                decide (∃ j ∈ A i, l.val = 2 * j.val + (if j = i then 1 else 0))) ∧
          ∃ level : ℕ → ℕ, (∀ w < 2 * n, level w = 0) ∧
            ∀ j < C.size, level (2 * n + j) ≤ h ∧
              ∀ w ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs, level w < level (2 * n + j)) ∧
      ∀ (M : Bool → Fin n → Finset (Fin n)) (C : Circuit), (∀ i, P i ⊆ M false i) →
        (PEqualNP.MetaComplexity.NestedCover.ReadsBack (2 * n) C ∧
          (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
          ∀ b i, ∃ w < 2 * n + C.size, ∀ l : Fin (2 * n),
            (C.wires (List.ofFn (fun z : Fin (2 * n) => decide (z = l)))).getD w false =
              decide (∃ j ∈ M b i, l.val = 2 * j.val + (if j = i then 1 else 0))) →
        k * omitCount (M false) ≤ 8 * E * (2 * (h + 2) * (2 * C.size + n) + C.size + 2) ∧
        ∀ d : ℕ,
          (∃ level : ℕ → ℕ, (∀ w < 2 * n, level w = 0) ∧
            ∀ j < C.size, level (2 * n + j) ≤ d ∧
              ∀ w ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs, level w < level (2 * n + j)) →
          2 ^ (n * d) ≤ 2 ^ C.size * Finset.univ.prod (fun i : Fin n => 2 ^ d + 1 - (M false i).card) := by
  dsimp only
  obtain ⟨H, hH, σ, hgood_presc⟩ := exists_good_prescription n h k hh hhi hk
  obtain ⟨hHsub, hHcard⟩ := Finset.mem_powersetCard.mp hH
  refine ⟨presc H σ, presc_self H σ, ?_, ?_, ?_⟩
  · rw [presc_erase_sum H hHsub σ, hHcard]
  · refine ⟨compSet σ, presc_subset_compSet H hHsub σ, compSet_fits σ, ?_⟩
    apply exists_shallow_circuit (compSet σ)
    intro i
    refine ⟨⟨i, Finset.mem_insert_self i _⟩, ?_⟩
    have hm_le : n / 2 + 1 ≤ 2 ^ h := by
      have hp : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [pow_succ]; ring
      omega
    exact le_trans (compSet_card_le σ i) hm_le
  · intro M C hP ⟨hRB, hOR2, hwire⟩
    constructor
    · by_cases hsE : C.size < (n / 2).choose 2
      · obtain ⟨t, ht⟩ := exists_tuple_of_makes M C hRB hOR2 hwire
        have hcomp : compat H σ (rowOfTuple t) := by
          rw [ht]; exact compat_of_presc_subset H σ (M false) hP
        have hbd := hgood_presc C.size hsE t hcomp
        rwa [ht] at hbd
      · have hle : k ≤ 2 * (h + 2) * (2 * C.size + n) + C.size + 2 := by omega
        have hu := omitCount_le n (M false)
        calc k * omitCount (M false)
            ≤ k * (8 * (n / 2).choose 2) := Nat.mul_le_mul_left k hu
          _ = 8 * (n / 2).choose 2 * k := by ring
          _ ≤ 8 * (n / 2).choose 2 * (2 * (h + 2) * (2 * C.size + n) + C.size + 2) :=
              Nat.mul_le_mul_left _ hle
    · intro d ⟨level, hlv0, hlv_gate⟩
      exact partB_bound M C (fun i => hP i (presc_self H σ i)) hRB hOR2 hwire d level hlv0 hlv_gate

end PEqualNP.Outside.L_lib_1880_aux

open PEqualNP.Outside.L_lib_1880_aux in
theorem PEqualNP.Outside.L_lib_1880 : ∀ n : Nat, 3 ≤ n →
  let fits := fun (M : Bool → Fin n → Finset (Fin n)) =>
    ∀ i z, i ≠ z → ∃ j ∈ M false i, j ∈ M true z ∧ (j = i ↔ j ≠ z)
  let makes := fun (M : Bool → Fin n → Finset (Fin n)) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (2*n) C ∧
    (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧ g.inputs.length = 2) ∧
    ∀ b i, ∃ w < 2*n+C.size, ∀ l : Fin (2*n),
      (C.wires (List.ofFn (fun h : Fin (2*n) => decide (h = l)))).getD w false =
        decide (∃ j ∈ M b i, l.val = 2*j.val + (if j = i then 1 else 0))
  let shallow := fun (C : PEqualNP.CircuitLowerBounds.Circuit) (h : Nat) =>
    ∃ level : Nat → Nat, (∀ w < 2*n, level w = 0) ∧
      ∀ j < C.size, level (2*n+j) ≤ h ∧
        ∀ w ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs, level w < level (2*n+j)
  ∀ h k : Nat, 2 ≤ h → 2^h ≤ n → n < 2^(h+1) →
  let E := (n/2).choose 2
  k ≤ E →
  ∃ P : Fin n → Finset (Fin n), (∀ i, i ∈ P i) ∧
    Finset.univ.sum (fun i : Fin n => ((P i).erase i).card) = 4*k ∧
    (∃ A : Fin n → Finset (Fin n), (∀ i, P i ⊆ A i) ∧
      fits (fun _ => A) ∧ ∃ C, makes (fun _ => A) C ∧ shallow C h) ∧
    ∀ M C, (∀ i, P i ⊆ M false i) → makes M C →
      let u := Finset.univ.sum (fun i : Fin n =>
        (Finset.univ.filter (fun j : Fin n =>
          i.val < 2*(n/2) ∧ j.val < 2*(n/2) ∧ i.val/2 ≠ j.val/2 ∧ j ∉ M false i)).card)
      k*u ≤ 8*E*(2*(h+2)*(2*C.size+n)+C.size+2) ∧
      ∀ d : Nat, shallow C d →
        2^(n*d) ≤ 2^C.size * Finset.univ.prod (fun i : Fin n => 2^d+1-(M false i).card) := by
  intro n _
  dsimp only
  intro h k hh _ hhi hk
  exact L_lib_1880_core n h k hh hhi hk

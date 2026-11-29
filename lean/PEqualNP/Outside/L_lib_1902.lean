import Mathlib.Tactic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1902

namespace P2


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



-- =====================================================================
-- Section 8: Local Degree Tail Bound & Bounded-Degree Good Prescription
-- =====================================================================

private lemma choose_mul_fact_le_pow' (m k : ℕ) : m.choose k * k.factorial ≤ m ^ k := by
  have h1 : m.descFactorial k = k.factorial * m.choose k := Nat.descFactorial_eq_factorial_mul_choose m k
  have h2 : m.descFactorial k ≤ m ^ k := Nat.descFactorial_le_pow m k
  rw [Nat.mul_comm, ← h1]; exact h2

private lemma fact_ge_pow2' : ∀ k : ℕ, 1 ≤ k → 2 ^ (k - 1) ≤ k.factorial
  | 0, h => by omega
  | 1, _ => by decide
  | k + 2, _ => by
    have ih := fact_ge_pow2' (k + 1) (by omega)
    rw [Nat.factorial_succ]
    have hpow : 2 ^ (k + 2 - 1) = 2 * 2 ^ (k + 1 - 1) := by
      have : k + 2 - 1 = (k + 1 - 1) + 1 := by omega
      rw [this, pow_succ]; ring
    rw [hpow]
    calc 2 * 2 ^ (k + 1 - 1) ≤ 2 * (k + 1).factorial := Nat.mul_le_mul_left 2 ih
      _ ≤ (k + 2) * (k + 1).factorial := Nat.mul_le_mul_right _ (by omega)

private lemma succ_pow_le_three_mul_pow' (s : ℕ) (hs : 1 ≤ s) : (s + 1) ^ s ≤ 3 * s ^ s := by
  have hsum2 : ∀ m : ℕ, (∑ k ∈ Finset.range m, 2 ^ (k + 1)) + 2 = 2 ^ (m + 1) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hp : 2 ^ (m + 2) = 2 ^ (m + 1) + 2 ^ (m + 1) := by rw [pow_succ]; ring
      omega
  have hmul : 2 ^ s * (s + 1) ^ s ≤ 2 ^ s * (3 * s ^ s) := by
    rw [add_comm s 1, add_pow]
    have hterm : ∀ k ∈ Finset.range (s + 1),
        2 ^ s * (1 ^ k * s ^ (s - k) * s.choose k) ≤
          (if k = 0 then 2 ^ s else 2 ^ (s + 1 - k)) * s ^ s := by
      intro k hk
      have hks : k ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp only [one_pow, one_mul]
      by_cases hk0 : k = 0
      · subst hk0; simp
      · rw [if_neg hk0]
        have hf : 2 ^ (k - 1) ≤ k.factorial := fact_ge_pow2' k (by omega)
        have hc : s.choose k * k.factorial ≤ s ^ k := choose_mul_fact_le_pow' s k
        have hstep : 2 ^ (k - 1) * (s ^ (s - k) * s.choose k) ≤ s ^ s := by
          calc 2 ^ (k - 1) * (s ^ (s - k) * s.choose k)
              = s ^ (s - k) * (s.choose k * 2 ^ (k - 1)) := by ring
            _ ≤ s ^ (s - k) * (s.choose k * k.factorial) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hf)
            _ ≤ s ^ (s - k) * s ^ k := Nat.mul_le_mul_left _ hc
            _ = s ^ ((s - k) + k) := (pow_add s (s - k) k).symm
            _ = s ^ s := by rw [Nat.sub_add_cancel hks]
        have hpow : 2 ^ s = 2 ^ (s + 1 - k) * 2 ^ (k - 1) := by rw [← pow_add]; congr 1; omega
        rw [hpow, mul_assoc]; exact Nat.mul_le_mul_left (2 ^ (s + 1 - k)) hstep
    have hsum := Finset.sum_le_sum hterm
    rw [← Finset.sum_mul] at hsum
    have hcoeff : (∑ k ∈ Finset.range (s + 1), if k = 0 then 2 ^ s else 2 ^ (s + 1 - k)) ≤ 3 * 2 ^ s := by
      rw [Finset.sum_range_succ']; simp only [ite_true]
      have hrest : (∑ k ∈ Finset.range s, if k + 1 = 0 then 2 ^ s else 2 ^ (s + 1 - (k + 1))) =
          ∑ k ∈ Finset.range s, 2 ^ (s - k) := Finset.sum_congr rfl fun k _ => by simp
      rw [hrest]
      have hrev : (∑ k ∈ Finset.range s, 2 ^ (s - k)) = ∑ k ∈ Finset.range s, 2 ^ (k + 1) := by
        have := Finset.sum_range_reflect (fun k => 2 ^ (k + 1)) s
        rw [← this]; refine Finset.sum_congr rfl fun k hk => by have := Finset.mem_range.mp hk; congr 1; omega
      rw [hrev]
      have hg := hsum2 s
      have hp : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ]; ring
      omega
    calc 2 ^ s * ∑ k ∈ Finset.range (s + 1), 1 ^ k * s ^ (s - k) * s.choose k
        = ∑ k ∈ Finset.range (s + 1), 2 ^ s * (1 ^ k * s ^ (s - k) * s.choose k) := Finset.mul_sum ..
      _ ≤ (∑ k ∈ Finset.range (s + 1), if k = 0 then 2 ^ s else 2 ^ (s + 1 - k)) * s ^ s := hsum
      _ ≤ (3 * 2 ^ s) * s ^ s := Nat.mul_le_mul_right _ hcoeff
      _ = 2 ^ s * (3 * s ^ s) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (by positivity)

private lemma pow_self_le_three_pow_mul_fact' : ∀ s : ℕ, s ^ s ≤ 3 ^ s * s.factorial
  | 0 => by simp
  | s + 1 => by
    by_cases hs : s = 0
    · subst hs; simp
    · have ih := pow_self_le_three_pow_mul_fact' s
      have h3 := succ_pow_le_three_mul_pow' s (by omega)
      calc (s + 1) ^ (s + 1) = (s + 1) * (s + 1) ^ s := by rw [pow_succ]; ring
        _ ≤ (s + 1) * (3 * s ^ s) := Nat.mul_le_mul_left _ h3
        _ ≤ (s + 1) * (3 * (3 ^ s * s.factorial)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ih)
        _ = 3 ^ (s + 1) * (s + 1).factorial := by rw [pow_succ, Nat.factorial_succ]; ring

private lemma pow_mul_choose_le_three_pow (k t : ℕ) : t ^ t * k.choose t ≤ (3 * k) ^ t := by
  have h1 : t.factorial * (t ^ t * k.choose t) ≤ t.factorial * (3 * k) ^ t := by
    have ha := choose_mul_fact_le_pow' k t
    have hb := pow_self_le_three_pow_mul_fact' t
    calc t.factorial * (t ^ t * k.choose t)
        = t ^ t * (k.choose t * t.factorial) := by ring
      _ ≤ (3 ^ t * t.factorial) * k ^ t := Nat.mul_le_mul hb ha
      _ = t.factorial * (3 * k) ^ t := by rw [mul_pow]; ring
  exact Nat.le_of_mul_le_mul_left h1 (Nat.factorial_pos t)

private def incPairs (m : ℕ) (v : Fin m) : Finset (Fin m × Fin m) :=
  (pairSet m).filter (fun e => e.1 = v ∨ e.2 = v)

private lemma card_incPairs (m : ℕ) (v : Fin m) : (incPairs m v).card = m - 1 := by
  have hbij : (incPairs m v).card = ((Finset.univ : Finset (Fin m)).erase v).card := by
    refine Finset.card_bij (fun e _ => if e.1 = v then e.2 else e.1) ?_ ?_ ?_
    · intro e he
      have hm := Finset.mem_filter.mp he
      have hlt := (Finset.mem_filter.mp hm.1).2
      rw [Finset.mem_erase]
      split_ifs with h1
      · exact ⟨fun h => by rw [← h1] at h; have := congrArg Fin.val h; omega, Finset.mem_univ _⟩
      · rcases hm.2 with rfl | h2
        · exact absurd rfl h1
        · exact ⟨fun h => by rw [← h2] at h; have := congrArg Fin.val h; omega, Finset.mem_univ _⟩
    · intro e1 h1 e2 h2 heq
      have hm1 := Finset.mem_filter.mp h1; have hlt1 := (Finset.mem_filter.mp hm1.1).2
      have hm2 := Finset.mem_filter.mp h2; have hlt2 := (Finset.mem_filter.mp hm2.1).2
      by_cases ha : e1.1 = v
      · by_cases hb : e2.1 = v
        · simp only [ha, hb, ↓reduceIte] at heq
          exact Prod.ext (ha.trans hb.symm) heq
        · simp only [ha, hb, ↓reduceIte] at heq
          rcases hm2.2 with rfl | h2b; exact absurd rfl hb
          exfalso; rw [ha] at hlt1; rw [h2b] at hlt2; rw [heq] at hlt1; omega
      · by_cases hb : e2.1 = v
        · simp only [ha, hb, ↓reduceIte] at heq
          rcases hm1.2 with rfl | h1b; exact absurd rfl ha
          exfalso; rw [h1b] at hlt1; rw [hb] at hlt2; rw [← heq] at hlt2; omega
        · simp only [ha, hb, ↓reduceIte] at heq
          rcases hm1.2 with rfl | h1b; exact absurd rfl ha
          rcases hm2.2 with rfl | h2b; exact absurd rfl hb
          exact Prod.ext heq (h1b.trans h2b.symm)
    · intro u hu
      have hne : u ≠ v := (Finset.mem_erase.mp hu).1
      have hne_val : u.val ≠ v.val := fun h => hne (Fin.ext h)
      by_cases hlt : u.val < v.val
      · refine ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, Or.inr rfl⟩, ?_⟩
        simp [hne]
      · have hgt : v.val < u.val := by omega
        refine ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Or.inl rfl⟩, ?_⟩
        simp
  rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]

private def hDeg {m : ℕ} (H : Finset (Fin m × Fin m)) (v : Fin m) : ℕ :=
  (H.filter (fun e => e.1 = v ∨ e.2 = v)).card

private lemma card_high_deg_le (m k t : ℕ) (v : Fin m) (htk : t ≤ k) :
    (((pairSet m).powersetCard k).filter (fun H => t ≤ hDeg H v)).card ≤
      (m - 1).choose t * (m.choose 2 - t).choose (k - t) := by
  let S : Finset (Finset (Fin m × Fin m)) :=
    ((pairSet m).powersetCard k).filter (fun H => t ≤ hDeg H v)
  have hsub : S ⊆ ((incPairs m v).powersetCard t).biUnion (fun T =>
      (((pairSet m) \ T).powersetCard (k - t)).image (fun R => T ∪ R)) := by
    intro H hH
    have hm := Finset.mem_filter.mp hH
    have hHk := Finset.mem_powersetCard.mp hm.1
    have hdeg_eq : H.filter (fun e => e.1 = v ∨ e.2 = v) ⊆ incPairs m v := by
      intro e he; have := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨hHk.1 this.1, this.2⟩
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hm.2
    have hTinc : T ∈ (incPairs m v).powersetCard t :=
      Finset.mem_powersetCard.mpr ⟨Finset.Subset.trans hTsub hdeg_eq, hTcard⟩
    have hTH : T ⊆ H := Finset.Subset.trans hTsub (Finset.filter_subset _ _)
    refine Finset.mem_biUnion.mpr ⟨T, hTinc, Finset.mem_image.mpr ⟨H \ T, ?_, Finset.union_sdiff_of_subset hTH⟩⟩
    refine Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff hHk.1 (Finset.Subset.refl T), ?_⟩
    rw [Finset.card_sdiff_of_subset hTH, hHk.2, hTcard]
  calc S.card
      ≤ (((incPairs m v).powersetCard t).biUnion (fun T =>
          (((pairSet m) \ T).powersetCard (k - t)).image (fun R => T ∪ R))).card := Finset.card_le_card hsub
    _ ≤ ((incPairs m v).powersetCard t).sum (fun T =>
          ((((pairSet m) \ T).powersetCard (k - t)).image (fun R => T ∪ R)).card) := Finset.card_biUnion_le
    _ ≤ ((incPairs m v).powersetCard t).sum (fun T => (((pairSet m) \ T).powersetCard (k - t)).card) :=
          Finset.sum_le_sum fun _ _ => Finset.card_image_le
    _ = ((incPairs m v).powersetCard t).sum (fun _ => (m.choose 2 - t).choose (k - t)) := by
          refine Finset.sum_congr rfl fun T hT => ?_
          have hTm := Finset.mem_powersetCard.mp hT
          have hTsubP : T ⊆ pairSet m := Finset.Subset.trans hTm.1 (Finset.filter_subset _ _)
          rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hTsubP, card_pairSet, hTm.2]
    _ = (m - 1).choose t * (m.choose 2 - t).choose (k - t) := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, card_incPairs]

private lemma sum_pow2_shift_tight (E : ℕ) :
    (∑ s ∈ Finset.range E, 2 ^ (E - s)) < 2 ^ (E + 1) := by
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
    refine Finset.sum_congr rfl fun s hs => by have := Finset.mem_range.mp hs; congr 1; omega
  rw [hrev]; have := haux E; omega

private lemma exists_good_bounded_prescription (n h D : ℕ) (hh : 10 ≤ h)
    (hn_eq : n + 1 = 2 ^ (h + 1)) (hD_lo : 32 * (h + 1) ≤ D)
    (hD_hi : n * D ≤ (n / 2).choose 2) :
    ∃ H ∈ (pairSet (n / 2)).powersetCard (n * D),
      (∀ v : Fin (n / 2), hDeg H v ≤ 16 * D) ∧
      ∃ σ : Fin (n / 2) × Fin (n / 2) → Bool,
        ∀ s < (n / 2).choose 2,
          ∀ t : CircuitTuple n s,
            compat H σ (rowOfTuple t) →
            (n * D) * omitCount (rowOfTuple t) ≤
              8 * (n / 2).choose 2 * (2 * (h + 2) * (2 * s + n) + s + 2) := by
  set m := n / 2
  set E := m.choose 2
  set k := n * D
  set Ω := omegaSet n k
  have h2h_ge : 1024 ≤ 2 ^ h := by
    have : 2 ^ 10 ≤ 2 ^ h := Nat.pow_le_pow_right (by omega) hh
    simpa using this
  have h2h1 : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [pow_succ]; ring
  have hm_eq : m = 2 ^ h - 1 := by dsimp only [m]; omega
  have hn_m : n = 2 * m + 1 := by omega
  have hhi : n < 2 ^ (h + 1) := by omega
  have hk : k ≤ E := hD_hi
  have hΩ_card : Ω.card = E.choose k * 2 ^ (m * m) := by
    dsimp only [Ω, omegaSet, E, m]
    rw [Finset.card_product, Finset.card_powersetCard, card_pairSet, Finset.card_univ,
      Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  have hkm2 : k ≤ m * m := by
    have h1 : E ≤ m * m := by
      dsimp only [E]; rw [Nat.choose_two_right]
      exact le_trans (Nat.div_le_self _ 2) (Nat.mul_le_mul_left m (Nat.sub_le m 1))
    exact le_trans hk h1
  let B : ℕ → ℕ := fun s => 2 * (h + 2) * (2 * s + n) + s + 2
  let Bad : ∀ s : ℕ, Finset (CircuitTuple n s) := fun s =>
    Finset.univ.filter (fun t => 8 * E * B s < k * omitCount (rowOfTuple t))
  have hE_le : E < 2 ^ (2 * h) := by
    have hm_le : m < 2 ^ h := by omega
    have h1 : E ≤ m * m := by
      dsimp only [E]; rw [Nat.choose_two_right]
      exact le_trans (Nat.div_le_self _ 2) (Nat.mul_le_mul_left m (Nat.sub_le m 1))
    calc E ≤ m * m := h1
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
      have hEpos : 1 ≤ E := by dsimp only [E]; rw [Nat.choose_two_right]; have : 2 * 1 ≤ m * (m - 1) := Nat.mul_le_mul (by omega) (by omega); omega
      set R := rowOfTuple t
      set S := (pairSet m).sum (pairCap R)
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
        rw [hSeq]; exact pow2_mul_sub_pow_k_lt (2 * E) d k (B s) (by omega) hd_le hqB
      have helem : elemSym (pairSet m) k (pairCap R) * E ^ k ≤ E.choose k * S ^ k := by
        have hbase := elemSym_bound_two (pairSet m) k (by rw [card_pairSet]; exact hk)
          ((pairSet m).filter (fun e => pairCap R e = 2)).card (pairCap R)
          (fun e _ => pairCap_le_two R e) rfl
        rwa [card_pairSet] at hbase
      have hcc := card_compat_eq (n := n) hk R
      have hmul_pos : 0 < (2 * E) ^ k := Nat.pow_pos (by omega)
      have hpow_m : 2 ^ (m * m - k) * 2 ^ k = 2 ^ (m * m) := by
        rw [← pow_add, Nat.sub_add_cancel hkm2]
      have hfinal : (2 * E) ^ k * (2 ^ (B s) * (Ω.filter (fun ω : OmegaElem n => compat ω.1 ω.2 R)).card) ≤
          (2 * E) ^ k * Ω.card := by
        rw [hcc, hΩ_card]
        calc (2 * E) ^ k * (2 ^ (B s) * (2 ^ (m * m - k) * elemSym (pairSet m) k (pairCap R)))
            = 2 ^ (B s) * (elemSym (pairSet m) k (pairCap R) * E ^ k) * (2 ^ (m * m - k) * 2 ^ k) := by
                rw [mul_pow]; ring
          _ ≤ 2 ^ (B s) * (E.choose k * S ^ k) * 2 ^ (m * m) := by
                rw [hpow_m]
                exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ helem)
          _ = E.choose k * (2 ^ (B s) * S ^ k) * 2 ^ (m * m) := by ring
          _ ≤ E.choose k * (2 * E) ^ k * 2 ^ (m * m) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (le_of_lt hexp))
          _ = (2 * E) ^ k * (E.choose k * 2 ^ (m * m)) := by ring
      exact Nat.le_of_mul_le_mul_left hfinal hmul_pos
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
    rw [hΩ_card]; exact Nat.mul_pos (Nat.choose_pos hk) (by positivity)
  -- Circuit-bad total < Ω.card / 2
  have hbad_circ_half : 2 * (Finset.range E).sum (fun s =>
      (Bad s).sum (fun t => (Ω.filter (fun ω : OmegaElem n => compat ω.1 ω.2 (rowOfTuple t))).card)) < Ω.card := by
    have hmul : 2 ^ (E + 1) * (2 * (Finset.range E).sum (fun s =>
        (Bad s).sum (fun t => (Ω.filter (fun ω : OmegaElem n => compat ω.1 ω.2 (rowOfTuple t))).card))) <
        2 ^ (E + 1) * Ω.card := by
      have hstep : 2 ^ (E + 1) * (2 * (Finset.range E).sum (fun s =>
          (Bad s).sum (fun t => (Ω.filter (fun ω : OmegaElem n => compat ω.1 ω.2 (rowOfTuple t))).card))) =
          (Finset.range E).sum (fun s => 2 ^ (E - s) *
            (2 ^ (s + 2) * (Bad s).sum (fun t => (Ω.filter (fun ω : OmegaElem n => compat ω.1 ω.2 (rowOfTuple t))).card))) := by
        rw [← mul_assoc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs => ?_
        have hsE := Finset.mem_range.mp hs
        rw [← mul_assoc, ← pow_add, ← pow_succ]
        congr 2; omega
      rw [hstep]
      calc (Finset.range E).sum (fun s => 2 ^ (E - s) *
              (2 ^ (s + 2) * (Bad s).sum (fun t => (Ω.filter (fun ω : OmegaElem n => compat ω.1 ω.2 (rowOfTuple t))).card)))
          ≤ (Finset.range E).sum (fun s => 2 ^ (E - s) * Ω.card) :=
              Finset.sum_le_sum fun s hs => Nat.mul_le_mul_left _ (hper_s s hs)
        _ = ((Finset.range E).sum (fun s => 2 ^ (E - s))) * Ω.card := (Finset.sum_mul ..).symm
        _ < 2 ^ (E + 1) * Ω.card := Nat.mul_lt_mul_of_pos_right (sum_pow2_shift_tight E) hΩ_pos
    exact Nat.lt_of_mul_lt_mul_left hmul
  -- Degree-bad total: 2 * BadDeg.card ≤ Ω.card
  let BadDeg : Finset (OmegaElem n) := Ω.filter (fun ω => ∃ v : Fin m, 16 * D < hDeg ω.1 v)
  have hbad_deg_half : 2 * BadDeg.card ≤ Ω.card := by
    set t := 16 * D
    have htk : t ≤ k := by
      dsimp only [t, k]
      exact Nat.mul_le_mul_right D (by omega)
    have hper_v : ∀ v : Fin m,
        2 ^ (4 * D) * ((((pairSet m).powersetCard k).filter (fun H => t ≤ hDeg H v)).card) ≤ E.choose k := by
      intro v
      have hle1 := card_high_deg_le m k t v htk
      have hm1_le_E : m - 1 ≤ E := by
        dsimp only [E]; rw [Nat.choose_two_right]
        have : 2 * (m - 1) ≤ m * (m - 1) := Nat.mul_le_mul_right (m - 1) (by omega)
        omega
      have hhyp := hypergeom_term_le (m - 1) E k t hm1_le_E htk hk
      have hpowE : E ^ k = E ^ t * E ^ (k - t) := by rw [← pow_add, Nat.add_sub_cancel' htk]
      rw [hpowE] at hhyp
      have hEpos : 0 < E := by omega
      have hhyp' : (m - 1).choose t * (E - t).choose (k - t) * E ^ t ≤ E.choose k * k.choose t * (m - 1) ^ t := by
        have hmul : ((m - 1).choose t * (E - t).choose (k - t) * E ^ t) * E ^ (k - t) ≤
            (E.choose k * k.choose t * (m - 1) ^ t) * E ^ (k - t) := by
          calc ((m - 1).choose t * (E - t).choose (k - t) * E ^ t) * E ^ (k - t)
              = (m - 1).choose t * (E - t).choose (k - t) * (E ^ t * E ^ (k - t)) := by ring
            _ ≤ E.choose k * k.choose t * (m - 1) ^ t * E ^ (k - t) := hhyp
        exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos hEpos)
      have hstep2 : (t * E) ^ t * ((m - 1).choose t * (E - t).choose (k - t)) ≤
          (3 * (m - 1) * k) ^ t * E.choose k := by
        have hch := pow_mul_choose_le_three_pow k t
        calc (t * E) ^ t * ((m - 1).choose t * (E - t).choose (k - t))
            = t ^ t * ((m - 1).choose t * (E - t).choose (k - t) * E ^ t) := by rw [mul_pow]; ring
          _ ≤ t ^ t * (E.choose k * k.choose t * (m - 1) ^ t) := Nat.mul_le_mul_left _ hhyp'
          _ = (t ^ t * k.choose t) * (m - 1) ^ t * E.choose k := by ring
          _ ≤ (3 * k) ^ t * (m - 1) ^ t * E.choose k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hch)
          _ = (3 * (m - 1) * k) ^ t * E.choose k := by rw [← mul_pow]; congr 2; ring
      have h2E : 2 * E = m * (m - 1) := by
        dsimp only [E]; rw [Nat.choose_two_right]
        have heven : 2 ∣ m * (m - 1) := by
          rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
          · exact ⟨r * (r + r - 1), by rw [hr]; ring⟩
          · exact ⟨(2 * r + 1) * r, by rw [hr]; simp only [Nat.add_sub_cancel]; ring⟩
        exact Nat.mul_div_cancel' heven
      have hlin : 16 * (3 * (m - 1) * k) ≤ 13 * (t * E) := by
        have h1 : 2 * (16 * (3 * (m - 1) * k)) = 96 * n * D * (m - 1) := by dsimp only [k]; ring
        have h2 : 2 * (13 * (t * E)) = 208 * m * D * (m - 1) := by
          calc 2 * (13 * (t * E)) = 13 * (16 * D) * (2 * E) := by dsimp only [t]; ring
            _ = 13 * (16 * D) * (m * (m - 1)) := by rw [h2E]
            _ = 208 * m * D * (m - 1) := by ring
        have h3 : 96 * n ≤ 208 * m := by omega
        have h4 : 96 * n * D * (m - 1) ≤ 208 * m * D * (m - 1) :=
          Nat.mul_le_mul_right (m - 1) (Nat.mul_le_mul_right D h3)
        omega
      have hpow13 : 2 ^ (4 * D) * 13 ^ t ≤ 16 ^ t := by
        have ht4 : t = 4 * (4 * D) := by dsimp only [t]; ring
        have hbase : 2 * 13 ^ 4 ≤ 16 ^ 4 := by decide
        calc 2 ^ (4 * D) * 13 ^ t = 2 ^ (4 * D) * (13 ^ 4) ^ (4 * D) := by rw [ht4, pow_mul 13]
          _ = (2 * 13 ^ 4) ^ (4 * D) := (mul_pow ..).symm
          _ ≤ (16 ^ 4) ^ (4 * D) := Nat.pow_le_pow_left hbase _
          _ = 16 ^ t := by rw [ht4, pow_mul 16]
      have hpow_bd : 2 ^ (4 * D) * (3 * (m - 1) * k) ^ t ≤ (t * E) ^ t := by
        have hmul : 16 ^ t * (2 ^ (4 * D) * (3 * (m - 1) * k) ^ t) ≤ 16 ^ t * (t * E) ^ t := by
          calc 16 ^ t * (2 ^ (4 * D) * (3 * (m - 1) * k) ^ t)
              = 2 ^ (4 * D) * (16 * (3 * (m - 1) * k)) ^ t := by rw [mul_pow 16]; ring
            _ ≤ 2 ^ (4 * D) * (13 * (t * E)) ^ t := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlin t)
            _ = (2 ^ (4 * D) * 13 ^ t) * (t * E) ^ t := by rw [mul_pow 13]; ring
            _ ≤ 16 ^ t * (t * E) ^ t := Nat.mul_le_mul_right _ hpow13
        exact Nat.le_of_mul_le_mul_left hmul (by positivity)
      have hfin : (t * E) ^ t * (2 ^ (4 * D) * ((m - 1).choose t * (E - t).choose (k - t))) ≤
          (t * E) ^ t * E.choose k := by
        calc (t * E) ^ t * (2 ^ (4 * D) * ((m - 1).choose t * (E - t).choose (k - t)))
            = 2 ^ (4 * D) * ((t * E) ^ t * ((m - 1).choose t * (E - t).choose (k - t))) := by ring
          _ ≤ 2 ^ (4 * D) * ((3 * (m - 1) * k) ^ t * E.choose k) := Nat.mul_le_mul_left _ hstep2
          _ = (2 ^ (4 * D) * (3 * (m - 1) * k) ^ t) * E.choose k := by ring
          _ ≤ (t * E) ^ t * E.choose k := Nat.mul_le_mul_right _ hpow_bd
      have htE_pos : 0 < (t * E) ^ t := Nat.pow_pos (Nat.mul_pos (by dsimp only [t]; omega) hEpos)
      exact le_trans (Nat.mul_le_mul_left _ hle1) (Nat.le_of_mul_le_mul_left hfin htE_pos)
    have hBadDeg_sub : BadDeg ⊆
        (((Finset.univ : Finset (Fin m)).biUnion (fun v =>
          ((pairSet m).powersetCard k).filter (fun H => t ≤ hDeg H v))) ×ˢ
          (Finset.univ : Finset (Fin m × Fin m → Bool))) := by
      intro ω hω
      have hm := Finset.mem_filter.mp hω
      obtain ⟨v, hv⟩ := hm.2
      have hωp := Finset.mem_product.mp hm.1
      refine Finset.mem_product.mpr ⟨Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v,
        Finset.mem_filter.mpr ⟨hωp.1, le_of_lt hv⟩⟩, Finset.mem_univ _⟩
    have h2m_lt : 2 * m ≤ 2 ^ (4 * D) := by
      have h1 : 2 * m < 2 ^ (h + 1) := by omega
      have h2 : 2 ^ (h + 1) ≤ 2 ^ (4 * D) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hH_sum : 2 * ((Finset.univ : Finset (Fin m)).biUnion (fun v =>
        ((pairSet m).powersetCard k).filter (fun H => t ≤ hDeg H v))).card ≤ E.choose k := by
      have hmul : 2 ^ (4 * D) * ((Finset.univ : Finset (Fin m)).biUnion (fun v =>
          ((pairSet m).powersetCard k).filter (fun H => t ≤ hDeg H v))).card ≤
          m * E.choose k := by
        calc 2 ^ (4 * D) * ((Finset.univ : Finset (Fin m)).biUnion (fun v =>
                ((pairSet m).powersetCard k).filter (fun H => t ≤ hDeg H v))).card
            ≤ 2 ^ (4 * D) * (Finset.univ : Finset (Fin m)).sum (fun v =>
                (((pairSet m).powersetCard k).filter (fun H => t ≤ hDeg H v)).card) :=
                Nat.mul_le_mul_left _ Finset.card_biUnion_le
          _ = (Finset.univ : Finset (Fin m)).sum (fun v =>
                2 ^ (4 * D) * (((pairSet m).powersetCard k).filter (fun H => t ≤ hDeg H v)).card) :=
                Finset.mul_sum ..
          _ ≤ (Finset.univ : Finset (Fin m)).sum (fun _ => E.choose k) := Finset.sum_le_sum fun v _ => hper_v v
          _ = m * E.choose k := by rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fin]
      have hstep : 2 ^ (4 * D) * (2 * ((Finset.univ : Finset (Fin m)).biUnion (fun v =>
          ((pairSet m).powersetCard k).filter (fun H => t ≤ hDeg H v))).card) ≤
          2 ^ (4 * D) * E.choose k := by
        calc 2 ^ (4 * D) * (2 * ((Finset.univ : Finset (Fin m)).biUnion (fun v =>
                ((pairSet m).powersetCard k).filter (fun H => t ≤ hDeg H v))).card)
            = 2 * (2 ^ (4 * D) * ((Finset.univ : Finset (Fin m)).biUnion (fun v =>
                ((pairSet m).powersetCard k).filter (fun H => t ≤ hDeg H v))).card) := by ring
          _ ≤ 2 * (m * E.choose k) := Nat.mul_le_mul_left 2 hmul
          _ = (2 * m) * E.choose k := by ring
          _ ≤ 2 ^ (4 * D) * E.choose k := Nat.mul_le_mul_right _ h2m_lt
      exact Nat.le_of_mul_le_mul_left hstep (by positivity)
    calc 2 * BadDeg.card
        ≤ 2 * (((Finset.univ : Finset (Fin m)).biUnion (fun v =>
            ((pairSet m).powersetCard k).filter (fun H => t ≤ hDeg H v))) ×ˢ
            (Finset.univ : Finset (Fin m × Fin m → Bool))).card := Nat.mul_le_mul_left 2 (Finset.card_le_card hBadDeg_sub)
      _ = (2 * ((Finset.univ : Finset (Fin m)).biUnion (fun v =>
            ((pairSet m).powersetCard k).filter (fun H => t ≤ hDeg H v))).card) * 2 ^ (m * m) := by
            rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_prod,
              Fintype.card_fin, Fintype.card_bool]; ring
      _ ≤ E.choose k * 2 ^ (m * m) := Nat.mul_le_mul_right _ hH_sum
      _ = Ω.card := hΩ_card.symm
  -- Combine: total bad < Ω.card, so a good (H, σ) exists!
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
    refine Finset.sum_congr rfl fun t _ => by rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  have htotal : Ω.sum (fun ω : OmegaElem n =>
      (if ω ∈ BadDeg then 1 else 0) +
      (Finset.range E).sum (fun s => ((Bad s).filter (fun t => compat ω.1 ω.2 (rowOfTuple t))).card)) < Ω.card := by
    rw [Finset.sum_add_distrib, hswap]
    have hbd_eq : Ω.sum (fun ω : OmegaElem n => if ω ∈ BadDeg then 1 else 0) = BadDeg.card := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      congr 1; ext ω; simp only [Finset.mem_filter, and_iff_right_iff_imp]
      intro h; exact (Finset.mem_filter.mp h).1
    rw [hbd_eq]; omega
  have hex : ∃ ω ∈ Ω, (if ω ∈ BadDeg then 1 else 0) +
      (Finset.range E).sum (fun s => ((Bad s).filter (fun t => compat ω.1 ω.2 (rowOfTuple t))).card) = 0 := by
    by_contra hall
    push_neg at hall
    have hge : Ω.card ≤ Ω.sum (fun ω : OmegaElem n =>
        (if ω ∈ BadDeg then 1 else 0) +
        (Finset.range E).sum (fun s => ((Bad s).filter (fun t => compat ω.1 ω.2 (rowOfTuple t))).card)) := by
      calc Ω.card = Ω.sum (fun _ => 1) := by simp
        _ ≤ _ := Finset.sum_le_sum fun ω hω => Nat.pos_of_ne_zero (hall ω hω)
    omega
  obtain ⟨⟨H, σ⟩, hω, hzero⟩ := hex
  have hH : H ∈ (pairSet m).powersetCard k := (Finset.mem_product.mp hω).1
  have hnot_deg : (H, σ) ∉ BadDeg := by
    intro hmem; rw [if_pos hmem] at hzero; omega
  have hdeg_le : ∀ v : Fin m, hDeg H v ≤ 16 * D := by
    intro v; by_contra hgt; push_neg at hgt
    exact hnot_deg (Finset.mem_filter.mpr ⟨hω, v, hgt⟩)
  refine ⟨H, hH, hdeg_le, σ, fun s hsE t hcomp => ?_⟩
  have hsum0 : (Finset.range E).sum (fun s' => ((Bad s').filter (fun t' => compat H σ (rowOfTuple t'))).card) = 0 := by
    rw [if_neg hnot_deg, zero_add] at hzero; exact hzero
  have hsz : ((Bad s).filter (fun t' => compat H σ (rowOfTuple t'))).card = 0 :=
    (Finset.sum_eq_zero_iff.mp hsum0) s (Finset.mem_range.mpr hsE)
  by_contra hgt; push_neg at hgt
  have hmem : t ∈ (Bad s).filter (fun t' => compat H σ (rowOfTuple t')) :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ t, hgt⟩, hcomp⟩
  have hpos := Finset.card_pos.mpr ⟨t, hmem⟩
  omega

private lemma presc_local_deg_le {n B : ℕ} (H : Finset (Fin (n / 2) × Fin (n / 2)))
    (hH : H ⊆ pairSet (n / 2)) (σ : Fin (n / 2) × Fin (n / 2) → Bool)
    (hdeg : ∀ v : Fin (n / 2), hDeg H v ≤ B) (i : Fin n) :
    ((presc H σ i).erase i).card ≤ 2 * B ∧
    ((Finset.univ : Finset (Fin n)).filter (fun z => z ≠ i ∧ i ∈ presc H σ z)).card ≤ 2 * B := by
  let m := n / 2
  have hmem_presc : ∀ a b : Fin n, a ≠ b → b ∈ presc H σ a →
      ∃ e ∈ H, (a, b) ∈ crossEdges (n := n) e := by
    intro a b hne hb
    dsimp only [presc] at hb
    rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact absurd rfl hne
    · obtain ⟨e, heH, hab⟩ := (Finset.mem_filter.mp hb').2
      refine ⟨e, heH, ?_⟩
      dsimp only [crossEdges]; cases hσ : σ e
      · rw [hσ] at hab; exact Finset.mem_union_left _ hab
      · rw [hσ] at hab; exact Finset.mem_union_right _ hab
  have haux : ∀ (S : Finset (Fin n)),
      (∀ z ∈ S, ∃ e ∈ H, (i, z) ∈ crossEdges (n := n) e ∨ (z, i) ∈ crossEdges (n := n) e) →
      S.card ≤ 2 * B := by
    intro S hS
    by_cases hi : i.val < 2 * m
    · let v : Fin m := ⟨i.val / 2, by omega⟩
      let inc := H.filter (fun e => e.1 = v ∨ e.2 = v)
      let pairFin : Fin m → Finset (Fin n) := fun u =>
        {⟨2 * u.val, by have := u.isLt; omega⟩, ⟨2 * u.val + 1, by have := u.isLt; omega⟩}
      have hmem_pairFin : ∀ (u : Fin m) (z : Fin n), z.val / 2 = u.val → z ∈ pairFin u := by
        intro u z hzu
        dsimp only [pairFin]
        rw [Finset.mem_insert, Finset.mem_singleton]
        by_cases hp : z.val % 2 = 0
        · left; exact Fin.ext (by dsimp; omega)
        · right; exact Fin.ext (by dsimp; omega)
      have hsub : S ⊆ inc.biUnion (fun e => pairFin (if e.1 = v then e.2 else e.1)) := by
        intro z hz
        obtain ⟨e, heH, hcr⟩ := hS z hz
        have hcr' : (i, z) ∈ crossEdges (n := n) e := by
          rcases hcr with h1 | h2
          · exact h1
          · have hp := (blockEdges_props e (hH heH)).2.2.2.2 (z, i) h2
            rw [mem_crossEdges_iff e (hH heH)]
            refine ⟨hp.2.1, hp.1, ?_⟩
            rcases hp.2.2 with ⟨a, b⟩ | ⟨a, b⟩
            · exact Or.inr ⟨b, a⟩
            · exact Or.inl ⟨b, a⟩
        have hp := (blockEdges_props e (hH heH)).2.2.2.2 (i, z) hcr'
        have hlt := (Finset.mem_filter.mp (hH heH)).2
        rcases hp.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have he1 : e.1 = v := Fin.ext h1.symm
          refine Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨heH, Or.inl he1⟩, ?_⟩
          rw [if_pos he1]; exact hmem_pairFin e.2 z h2
        · have he2 : e.2 = v := Fin.ext h1.symm
          have he1_ne : e.1 ≠ v := fun h => by
            have hv1 := congrArg Fin.val h; dsimp [v] at hv1; omega
          refine Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨heH, Or.inr he2⟩, ?_⟩
          rw [if_neg he1_ne]; exact hmem_pairFin e.1 z h2
      calc S.card
          ≤ (inc.biUnion (fun e => pairFin (if e.1 = v then e.2 else e.1))).card := Finset.card_le_card hsub
        _ ≤ inc.sum (fun e => (pairFin (if e.1 = v then e.2 else e.1)).card) := Finset.card_biUnion_le
        _ ≤ inc.sum (fun _ => 2) := Finset.sum_le_sum fun _ _ => Finset.card_le_two
        _ = 2 * inc.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ 2 * B := Nat.mul_le_mul_left 2 (hdeg v)
    · have hemp : S = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro z hz
        obtain ⟨e, heH, hcr⟩ := hS z hz
        rcases hcr with h1 | h2
        · have := (blockEdges_props e (hH heH)).2.2.2.2 (i, z) h1; exact hi this.1
        · have := (blockEdges_props e (hH heH)).2.2.2.2 (z, i) h2; exact hi this.2.1
      rw [hemp]; simp
  constructor
  · refine haux _ fun z hz => ?_
    have hm := Finset.mem_erase.mp hz
    obtain ⟨e, heH, hcr⟩ := hmem_presc i z hm.1.symm hm.2
    exact ⟨e, heH, Or.inl hcr⟩
  · refine haux _ fun z hz => ?_
    have hm := (Finset.mem_filter.mp hz).2
    obtain ⟨e, heH, hcr⟩ := hmem_presc z i hm.1 hm.2
    exact ⟨e, heH, Or.inr hcr⟩

private lemma L_lib_1902_presc (n h D : ℕ) (hh : 10 ≤ h)
    (hn_eq : n + 1 = 2 ^ (h + 1)) (hD_lo : 32 * (h + 1) ≤ D)
    (hD_hi : n * D ≤ (n / 2).choose 2) :
    let E := (n / 2).choose 2
    ∃ H ∈ (pairSet (n / 2)).powersetCard (n * D),
      (∀ v : Fin (n / 2), hDeg H v ≤ 16 * D) ∧
      ∃ σ : Fin (n / 2) × Fin (n / 2) → Bool,
        let P := presc (n := n) H σ
        (∀ i, i ∈ P i) ∧
        Finset.univ.sum (fun i : Fin n => ((P i).erase i).card) = 4 * n * D ∧
        (∀ i, ((P i).erase i).card ≤ 32 * D ∧
          ((Finset.univ : Finset (Fin n)).filter (fun z => z ≠ i ∧ i ∈ P z)).card ≤ 32 * D) ∧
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
          (n * D) * omitCount (M false) ≤ 8 * E * (2 * (h + 2) * (2 * C.size + n) + C.size + 2) ∧
          ∀ d : ℕ,
            (∃ level : ℕ → ℕ, (∀ w < 2 * n, level w = 0) ∧
              ∀ j < C.size, level (2 * n + j) ≤ d ∧
                ∀ w ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs, level w < level (2 * n + j)) →
            2 ^ (n * d) ≤ 2 ^ C.size * Finset.univ.prod (fun i : Fin n => 2 ^ d + 1 - (M false i).card) := by
  dsimp only
  obtain ⟨H, hH, hdeg, σ, hgood_presc⟩ := exists_good_bounded_prescription n h D hh hn_eq hD_lo hD_hi
  obtain ⟨hHsub, hHcard⟩ := Finset.mem_powersetCard.mp hH
  refine ⟨H, hH, hdeg, σ, presc_self H σ, ?_, fun i => by have := presc_local_deg_le H hHsub σ hdeg i; omega, ?_, ?_⟩
  · rw [presc_erase_sum H hHsub σ, hHcard]; ring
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
      · have hle : n * D ≤ 2 * (h + 2) * (2 * C.size + n) + C.size + 2 := by omega
        have hu := omitCount_le n (M false)
        calc (n * D) * omitCount (M false)
            ≤ (n * D) * (8 * (n / 2).choose 2) := Nat.mul_le_mul_left _ hu
          _ = 8 * (n / 2).choose 2 * (n * D) := by ring
          _ ≤ 8 * (n / 2).choose 2 * (2 * (h + 2) * (2 * C.size + n) + C.size + 2) :=
              Nat.mul_le_mul_left _ hle
    · intro d ⟨level, hlv0, hlv_gate⟩
      exact partB_bound M C (fun i => hP i (presc_self H σ i)) hRB hOR2 hwire d level hlv0 hlv_gate

end P2

namespace P3

open PEqualNP.CircuitLowerBounds
open P2

private lemma card_filter_add_not {α : Type*} [DecidableEq α] (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬p x)).card = s.card := by
  have hdisj : Disjoint (s.filter p) (s.filter (fun x => ¬p x)) := by
    rw [Finset.disjoint_left]; intro x h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hun : s.filter p ∪ s.filter (fun x => ¬p x) = s := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  rw [← Finset.card_union_of_disjoint hdisj, hun]

private lemma getD_eq_getElem_of_lt {α : Type*} (l : List α) (i : ℕ) (d : α) (h : i < l.length) :
    l.getD i d = l[i]'h := by
  simp [List.getD, List.getElem?_eq_getElem h]

private lemma getD_mem_of_lt {α : Type*} (l : List α) (i : ℕ) (d : α) (h : i < l.length) :
    l.getD i d ∈ l := by
  rw [getD_eq_getElem_of_lt l i d h]; exact List.getElem_mem h

private lemma getD_map_of_lt {α β : Type*} (f : α → β) (l : List α) (i : ℕ) (da : α) (db : β)
    (h : i < l.length) : (l.map f).getD i db = f (l.getD i da) := by
  rw [getD_eq_getElem_of_lt _ i db (by simp [h]), List.getElem_map, getD_eq_getElem_of_lt l i da h]

private lemma getD_range_of_lt (n i : ℕ) (h : i < n) : (List.range n).getD i 0 = i := by
  rw [getD_eq_getElem_of_lt _ i 0 (by simp [h]), List.getElem_range]

private lemma eraseIdx_map_eq {α β : Type*} (f : α → β) :
    ∀ (l : List α) (i : ℕ), (l.map f).eraseIdx i = (l.eraseIdx i).map f
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: tl, i + 1 => by simp [eraseIdx_map_eq f tl i]

-- Pure Nat AM-GM: m^m * prod a <= (sum a)^m
private lemma amgm_pow2 : ∀ (k : ℕ) (a : Fin (2 ^ k) → ℕ),
    (2 ^ k) ^ (2 ^ k) * Finset.univ.prod a ≤ (Finset.univ.sum a) ^ (2 ^ k)
  | 0, a => by simp
  | k + 1, a => by
    have hpow2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
    let aL : Fin (2 ^ k) → ℕ := fun i => a ⟨i.val, by have := i.isLt; omega⟩
    let aR : Fin (2 ^ k) → ℕ := fun i => a ⟨2 ^ k + i.val, by have := i.isLt; omega⟩
    have ihL := amgm_pow2 k aL
    have ihR := amgm_pow2 k aR
    have hsplit_sum : Finset.univ.sum a = Finset.univ.sum aL + Finset.univ.sum aR := by
      have h1 := (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun x : Fin (2 ^ (k + 1)) => x.val < 2 ^ k) a).symm
      rw [h1]
      congr 1
      · refine Finset.sum_bij
          (fun x hx => (⟨x.val, (Finset.mem_filter.mp hx).2⟩ : Fin (2 ^ k)))
          (fun _ _ => Finset.mem_univ _)
          (fun x1 _ x2 _ heq => Fin.ext (congrArg (fun z : Fin (2 ^ k) => z.val) heq))
          (fun i _ => ⟨⟨i.val, by have := i.isLt; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, Fin.ext rfl⟩)
          (fun _ _ => rfl)
      · refine Finset.sum_bij
          (fun x _ => (⟨x.val - 2 ^ k, by have := x.isLt; omega⟩ : Fin (2 ^ k)))
          (fun _ _ => Finset.mem_univ _)
          (fun x1 h1 x2 h2 heq => by
            have hx1 : ¬x1.val < 2 ^ k := (Finset.mem_filter.mp h1).2
            have hx2 : ¬x2.val < 2 ^ k := (Finset.mem_filter.mp h2).2
            have hv : x1.val - 2 ^ k = x2.val - 2 ^ k := congrArg (fun z : Fin (2 ^ k) => z.val) heq
            exact Fin.ext (by omega))
          (fun i _ => ⟨⟨2 ^ k + i.val, by have := i.isLt; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
            Fin.ext (by dsimp only; omega)⟩)
          (fun x hx => by
            have hge : ¬x.val < 2 ^ k := (Finset.mem_filter.mp hx).2
            dsimp only [aR]
            congr 1; exact Fin.ext (by dsimp only; omega))
    have hsplit_prod : Finset.univ.prod a = Finset.univ.prod aL * Finset.univ.prod aR := by
      have h1 := (Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun x : Fin (2 ^ (k + 1)) => x.val < 2 ^ k) a).symm
      rw [h1]
      congr 1
      · refine Finset.prod_bij
          (fun x hx => (⟨x.val, (Finset.mem_filter.mp hx).2⟩ : Fin (2 ^ k)))
          (fun _ _ => Finset.mem_univ _)
          (fun x1 _ x2 _ heq => Fin.ext (congrArg (fun z : Fin (2 ^ k) => z.val) heq))
          (fun i _ => ⟨⟨i.val, by have := i.isLt; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, Fin.ext rfl⟩)
          (fun _ _ => rfl)
      · refine Finset.prod_bij
          (fun x _ => (⟨x.val - 2 ^ k, by have := x.isLt; omega⟩ : Fin (2 ^ k)))
          (fun _ _ => Finset.mem_univ _)
          (fun x1 h1 x2 h2 heq => by
            have hx1 : ¬x1.val < 2 ^ k := (Finset.mem_filter.mp h1).2
            have hx2 : ¬x2.val < 2 ^ k := (Finset.mem_filter.mp h2).2
            have hv : x1.val - 2 ^ k = x2.val - 2 ^ k := congrArg (fun z : Fin (2 ^ k) => z.val) heq
            exact Fin.ext (by omega))
          (fun i _ => ⟨⟨2 ^ k + i.val, by have := i.isLt; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
            Fin.ext (by dsimp only; omega)⟩)
          (fun x hx => by
            have hge : ¬x.val < 2 ^ k := (Finset.mem_filter.mp hx).2
            dsimp only [aR]
            congr 1; exact Fin.ext (by dsimp only; omega))
    set SL := Finset.univ.sum aL
    set SR := Finset.univ.sum aR
    have h4 : 4 * (SL * SR) ≤ (SL + SR) ^ 2 := by
      by_cases h : SR ≤ SL
      · have hid : (SL + SR) ^ 2 = 4 * (SL * SR) + (SL - SR) ^ 2 := by zify [h]; ring
        omega
      · have h' : SL ≤ SR := by omega
        have hid : (SL + SR) ^ 2 = 4 * (SL * SR) + (SR - SL) ^ 2 := by zify [h']; ring
        omega
    have h4pow : 4 ^ (2 ^ k) * (SL ^ (2 ^ k) * SR ^ (2 ^ k)) ≤ (SL + SR) ^ (2 ^ (k + 1)) := by
      calc 4 ^ (2 ^ k) * (SL ^ (2 ^ k) * SR ^ (2 ^ k))
          = (4 * (SL * SR)) ^ (2 ^ k) := by rw [mul_pow, mul_pow]
        _ ≤ ((SL + SR) ^ 2) ^ (2 ^ k) := Nat.pow_le_pow_left h4 _
        _ = (SL + SR) ^ (2 ^ (k + 1)) := by rw [← pow_mul, pow_succ, mul_comm]
    have hpow_id : (2 ^ (k + 1)) ^ (2 ^ (k + 1)) =
        4 ^ (2 ^ k) * ((2 ^ k) ^ (2 ^ k) * (2 ^ k) ^ (2 ^ k)) := by
      have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
      conv_lhs => rw [hp, mul_pow]
      have h4e : (2 : ℕ) ^ (2 * 2 ^ k) = 4 ^ (2 ^ k) := by rw [pow_mul]; norm_num
      have h2e : (2 ^ k) ^ (2 * 2 ^ k) = (2 ^ k) ^ (2 ^ k) * (2 ^ k) ^ (2 ^ k) := by
        rw [mul_comm, pow_mul, pow_two]
      rw [h4e, h2e]
    rw [hsplit_sum, hsplit_prod, hpow_id]
    calc 4 ^ (2 ^ k) * ((2 ^ k) ^ (2 ^ k) * (2 ^ k) ^ (2 ^ k)) *
          (Finset.univ.prod aL * Finset.univ.prod aR)
        = 4 ^ (2 ^ k) * (((2 ^ k) ^ (2 ^ k) * Finset.univ.prod aL) *
            ((2 ^ k) ^ (2 ^ k) * Finset.univ.prod aR)) := by ring
      _ ≤ 4 ^ (2 ^ k) * (SL ^ (2 ^ k) * SR ^ (2 ^ k)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul ihL ihR)
      _ ≤ (SL + SR) ^ (2 ^ (k + 1)) := h4pow

private lemma amgm_nat (m : ℕ) (a : Fin m → ℕ) :
    m ^ m * Finset.univ.prod a ≤ (Finset.univ.sum a) ^ m := by
  by_cases hm0 : m = 0
  · subst hm0; simp
  set S := Finset.univ.sum a
  by_cases hS0 : S = 0
  · have hzero : ∃ i : Fin m, a i = 0 := by
      refine ⟨⟨0, by omega⟩, ?_⟩
      exact (Finset.sum_eq_zero_iff.mp hS0) ⟨0, by omega⟩ (Finset.mem_univ _)
    obtain ⟨i0, hi0⟩ := hzero
    have hp0 : Finset.univ.prod a = 0 := Finset.prod_eq_zero (Finset.mem_univ i0) hi0
    rw [hp0, mul_zero]; exact Nat.zero_le _
  have hm_le : m ≤ 2 ^ m := le_of_lt Nat.lt_two_pow_self
  let b : Fin (2 ^ m) → ℕ := fun i =>
    if h : i.val < m then m * a ⟨i.val, h⟩ else S
  have hcard_lt : (Finset.univ.filter (fun i : Fin (2 ^ m) => i.val < m)).card = m := by
    have hbij : (Finset.univ.filter (fun i : Fin (2 ^ m) => i.val < m)).card =
        (Finset.univ : Finset (Fin m)).card := by
      refine Finset.card_bij (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin m))
        (fun _ _ => Finset.mem_univ _)
        (fun i1 _ i2 _ heq => Fin.ext (congrArg (fun z : Fin m => z.val) heq))
        (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt hm_le⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have hcard_ge : (Finset.univ.filter (fun i : Fin (2 ^ m) => ¬i.val < m)).card = 2 ^ m - m := by
    have htot := card_filter_add_not (Finset.univ : Finset (Fin (2 ^ m))) (fun i : Fin (2 ^ m) => i.val < m)
    rw [Finset.card_univ, Fintype.card_fin, hcard_lt] at htot
    omega
  have hsum_b : Finset.univ.sum b = 2 ^ m * S := by
    have h1 := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin (2 ^ m) => i.val < m) b).symm
    rw [h1]
    have hL : (Finset.univ.filter (fun i : Fin (2 ^ m) => i.val < m)).sum b = m * S := by
      have hbij : (Finset.univ.filter (fun i : Fin (2 ^ m) => i.val < m)).sum b =
          (Finset.univ : Finset (Fin m)).sum (fun j => m * a j) := by
        refine Finset.sum_bij (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin m))
          (fun _ _ => Finset.mem_univ _)
          (fun i1 _ i2 _ heq => Fin.ext (congrArg (fun z : Fin m => z.val) heq))
          (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt hm_le⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
          (fun i hi => by
            have hlt : i.val < m := (Finset.mem_filter.mp hi).2
            exact dif_pos hlt)
      rw [hbij, ← Finset.mul_sum]
    have hR : (Finset.univ.filter (fun i : Fin (2 ^ m) => ¬i.val < m)).sum b = (2 ^ m - m) * S := by
      have hconst : (Finset.univ.filter (fun i : Fin (2 ^ m) => ¬i.val < m)).sum b =
          (Finset.univ.filter (fun i : Fin (2 ^ m) => ¬i.val < m)).sum (fun _ => S) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hge : ¬i.val < m := (Finset.mem_filter.mp hi).2
        dsimp only [b]; rw [dif_neg hge]
      rw [hconst, Finset.sum_const, smul_eq_mul, hcard_ge]
    rw [hL, hR, ← Nat.add_mul, Nat.add_sub_cancel' hm_le]
  have hprod_b : Finset.univ.prod b = m ^ m * Finset.univ.prod a * S ^ (2 ^ m - m) := by
    have h1 := (Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun i : Fin (2 ^ m) => i.val < m) b).symm
    rw [h1]
    have hL : (Finset.univ.filter (fun i : Fin (2 ^ m) => i.val < m)).prod b =
        m ^ m * Finset.univ.prod a := by
      have hbij : (Finset.univ.filter (fun i : Fin (2 ^ m) => i.val < m)).prod b =
          (Finset.univ : Finset (Fin m)).prod (fun j => m * a j) := by
        refine Finset.prod_bij (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin m))
          (fun _ _ => Finset.mem_univ _)
          (fun i1 _ i2 _ heq => Fin.ext (congrArg (fun z : Fin m => z.val) heq))
          (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt hm_le⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
          (fun i hi => by
            have hlt : i.val < m := (Finset.mem_filter.mp hi).2
            exact dif_pos hlt)
      rw [hbij, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hR : (Finset.univ.filter (fun i : Fin (2 ^ m) => ¬i.val < m)).prod b = S ^ (2 ^ m - m) := by
      have hconst : (Finset.univ.filter (fun i : Fin (2 ^ m) => ¬i.val < m)).prod b =
          (Finset.univ.filter (fun i : Fin (2 ^ m) => ¬i.val < m)).prod (fun _ => S) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        have hge : ¬i.val < m := (Finset.mem_filter.mp hi).2
        dsimp only [b]; rw [dif_neg hge]
      rw [hconst, Finset.prod_const, hcard_ge]
    rw [hL, hR]
  have ham := amgm_pow2 m b
  rw [hsum_b, hprod_b, mul_pow] at ham
  have hSsplit : S ^ (2 ^ m) = S ^ m * S ^ (2 ^ m - m) := by
    rw [← pow_add, Nat.add_sub_cancel' hm_le]
  rw [hSsplit] at ham
  have hmul : ((2 ^ m) ^ (2 ^ m) * S ^ (2 ^ m - m)) * (m ^ m * Finset.univ.prod a) ≤
      ((2 ^ m) ^ (2 ^ m) * S ^ (2 ^ m - m)) * S ^ m := by
    calc ((2 ^ m) ^ (2 ^ m) * S ^ (2 ^ m - m)) * (m ^ m * Finset.univ.prod a)
        = (2 ^ m) ^ (2 ^ m) * (m ^ m * Finset.univ.prod a * S ^ (2 ^ m - m)) := by ring
      _ ≤ (2 ^ m) ^ (2 ^ m) * (S ^ m * S ^ (2 ^ m - m)) := ham
      _ = ((2 ^ m) ^ (2 ^ m) * S ^ (2 ^ m - m)) * S ^ m := by ring
  have hpos : 0 < (2 ^ m) ^ (2 ^ m) * S ^ (2 ^ m - m) :=
    Nat.mul_pos (by positivity) (Nat.pow_pos (Nat.pos_of_ne_zero hS0))
  exact Nat.le_of_mul_le_mul_left hmul hpos

-- =====================================================================
-- Section 9: Chain-OR and Binary Leave-One-Out Tree
-- =====================================================================

private def chainOr (acc : ℕ) : List ℕ → ℕ → List Gate × ℕ
  | [], _ => ([], acc)
  | u :: us, m =>
    let r := chainOr m us (m + 1)
    (⟨GateOp.or, [acc, u]⟩ :: r.1, r.2)

private lemma chainOr_append (acc : ℕ) : ∀ (xs ys : List ℕ) (m : ℕ),
    chainOr acc (xs ++ ys) m =
      let r1 := chainOr acc xs m
      let r2 := chainOr r1.2 ys (m + r1.1.length)
      (r1.1 ++ r2.1, r2.2)
  | [], ys, m => by simp [chainOr]
  | x :: xs, ys, m => by
    simp only [List.cons_append, chainOr]
    have ih := chainOr_append m xs ys (m + 1)
    rw [ih]
    have hlen : m + (⟨GateOp.or, [acc, x]⟩ :: (chainOr m xs (m + 1)).1).length =
        m + 1 + (chainOr m xs (m + 1)).1.length := by simp; omega
    rw [hlen]

private lemma chainOr_props {n : ℕ} :
    ∀ (us : List ℕ) (acc m : ℕ),
      acc < m → (∀ u ∈ us, u < m) →
      let r := chainOr acc us m
      r.1.length = us.length ∧ OR2Good m r.1 ∧ r.2 < m + r.1.length ∧
      ∀ (s : List (Finset (Fin (2 * n)))),
        s.length = m →
        (suppFrom r.1 s).getD r.2 ∅ = s.getD acc ∅ ∪ unionSupp s us := by
  intro us
  induction us with
  | nil =>
    intro acc m hacc _
    dsimp only [chainOr]
    exact ⟨rfl, or2Good_nil m, by simpa using hacc, fun s _ => by simp [suppFrom, unionSupp_nil]⟩
  | cons u us ih =>
    intro acc m hacc hus
    dsimp only [chainOr]
    have hu : u < m := hus u List.mem_cons_self
    have hus' : ∀ v ∈ us, v < m + 1 := fun v hv => lt_trans (hus v (List.mem_cons_of_mem u hv)) (by omega)
    have hr := ih m (m + 1) (by omega) hus'
    set r := chainOr m us (m + 1)
    have hsp : (⟨GateOp.or, [acc, u]⟩ :: r.1) = [⟨GateOp.or, [acc, u]⟩] ++ r.1 := rfl
    have hgood : OR2Good m (⟨GateOp.or, [acc, u]⟩ :: r.1) := by
      rw [hsp]; exact or2Good_append (or2Good_single hacc hu) (by simpa using hr.2.1)
    refine ⟨by simp [hr.1], hgood, by simp; have := hr.2.2.1; omega, fun s hs => ?_⟩
    rw [hsp, suppFrom_append]
    set s1 := suppFrom [⟨GateOp.or, [acc, u]⟩] s
    have hs1_len : s1.length = m + 1 := by rw [length_suppFrom, hs]; simp
    have h2 := hr.2.2.2 s1 hs1_len
    rw [h2]
    have hm_eq : s1.getD m ∅ = s.getD acc ∅ ∪ s.getD u ∅ := by
      dsimp only [s1]; rw [← hs, getD_suppFrom_or2]
    have hcongr : unionSupp s1 us = unionSupp s us :=
      unionSupp_congr s1 s us (fun v hv => getD_suppFrom_lt [⟨GateOp.or, [acc, u]⟩] s v
        (by rw [hs]; exact hus v (List.mem_cons_of_mem u hv)))
    rw [hm_eq, hcongr, unionSupp_cons, Finset.union_assoc]

private lemma chainOr_level_append_single (H acc y m : ℕ) (xs : List ℕ) (lv : List ℕ)
    (hlv : lv.length = m) (hy : y < m)
    (h1_all : AllLvLe H (levelFrom (chainOr acc xs m).1 lv))
    (h1_lv : (levelFrom (chainOr acc xs m).1 lv).getD (chainOr acc xs m).2 0 < H)
    (hy_lv : lv.getD y 0 < H) :
    let r := chainOr acc (xs ++ [y]) m
    AllLvLe H (levelFrom r.1 lv) ∧
    (levelFrom r.1 lv).getD r.2 0 =
      max ((levelFrom (chainOr acc xs m).1 lv).getD (chainOr acc xs m).2 0) (lv.getD y 0) + 1 := by
  dsimp only
  rw [chainOr_append]
  dsimp only
  set r1 := chainOr acc xs m
  have hr2 : chainOr r1.2 [y] (m + r1.1.length) = ([⟨GateOp.or, [r1.2, y]⟩], m + r1.1.length) := rfl
  rw [hr2, levelFrom_append]
  set lv1 := levelFrom r1.1 lv
  have hlv1_len : lv1.length = m + r1.1.length := by rw [length_levelFrom, hlv]
  have hy_lv1 : lv1.getD y 0 = lv.getD y 0 := getD_levelFrom_lt r1.1 lv y (by rw [hlv]; exact hy)
  refine ⟨allLvLe_or2 h1_all h1_lv (by rw [hy_lv1]; exact hy_lv), ?_⟩
  rw [← hlv1_len, getD_levelFrom_or2, hy_lv1]

private def buildBinTree : ℕ → List ℕ → ℕ → List Gate × ℕ × List (List ℕ)
  | 0, ws, _ => ([], ws.getD 0 0, [[]])
  | d + 1, ws, m =>
    if ws.length ≤ 1 then ([], ws.getD 0 0, [[]])
    else
      let half := ws.length / 2
      let l1 := ws.take half
      let l2 := ws.drop half
      let r1 := buildBinTree d l1 m
      let m1 := m + r1.1.length
      let r2 := buildBinTree d l2 m1
      let m2 := m1 + r2.1.length
      (r1.1 ++ r2.1 ++ [⟨GateOp.or, [r1.2.1, r2.2.1]⟩], m2,
        r1.2.2.map (fun s => s ++ [r2.2.1]) ++ r2.2.2.map (fun s => s ++ [r1.2.1]))

private def SibOk (H base d : ℕ) (lv : List ℕ) (sib : List ℕ) (m : ℕ) : Prop :=
  sib.length ≤ d ∧ (∀ u ∈ sib, u < m) ∧
  (∀ (acc : ℕ) (lv' : List ℕ), lv'.length ≥ m → AllLvLe H lv' →
    (∀ u < m, lv'.getD u 0 = lv.getD u 0) →
    acc < lv'.length → lv'.getD acc 0 ≤ base →
    AllLvLe H (levelFrom (chainOr acc sib lv'.length).1 lv') ∧
    (levelFrom (chainOr acc sib lv'.length).1 lv').getD (chainOr acc sib lv'.length).2 0 ≤ base + d) ∧
  (∀ (u : ℕ) (us : List ℕ), sib = u :: us →
    ∀ (lv' : List ℕ), lv'.length ≥ m → AllLvLe H lv' →
    (∀ v < m, lv'.getD v 0 = lv.getD v 0) →
    AllLvLe H (levelFrom (chainOr u us lv'.length).1 lv') ∧
    (levelFrom (chainOr u us lv'.length).1 lv').getD (chainOr u us lv'.length).2 0 ≤ base + d)

private lemma sibOk_append_root {H base d : ℕ} {lv : List ℕ} {sib : List ℕ} {m m2 root : ℕ}
    (hsib : SibOk H base d lv sib m) (hm : m ≤ m2) (hroot : root < m2)
    (hbd : base + d < H)
    (lv2 : List ℕ) (hlv2_agree : ∀ u < m, lv2.getD u 0 = lv.getD u 0)
    (hroot_lv : lv2.getD root 0 ≤ base + d) :
    SibOk H base (d + 1) lv2 (sib ++ [root]) m2 := by
  refine ⟨by simp; have := hsib.1; omega, ?_, ?_, ?_⟩
  · intro u hu
    simp only [List.mem_append, List.mem_singleton] at hu
    rcases hu with h1 | rfl
    · exact lt_of_lt_of_le (hsib.2.1 u h1) hm
    · exact hroot
  · intro acc lv' hlen hAll hagree hacc hacc_lv
    have hagree1 : ∀ u < m, lv'.getD u 0 = lv.getD u 0 := fun u hu => by
      rw [hagree u (lt_of_lt_of_le hu hm), hlv2_agree u hu]
    have h1 := hsib.2.2.1 acc lv' (le_trans hm hlen) hAll hagree1 hacc hacc_lv
    have hroot_lv' : lv'.getD root 0 ≤ base + d := by rw [hagree root hroot]; exact hroot_lv
    have hstep := chainOr_level_append_single H acc root lv'.length sib lv' rfl
      (lt_of_lt_of_le hroot hlen) h1.1 (by omega) (by omega)
    exact ⟨hstep.1, by rw [hstep.2]; omega⟩
  · intro u us heq lv' hlen hAll hagree
    cases hs : sib with
    | nil =>
      rw [hs] at heq
      simp only [List.nil_append, List.cons.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      dsimp only [chainOr]
      refine ⟨hAll, ?_⟩
      simp only [levelFrom, List.foldl_nil]
      rw [hagree root hroot]; omega
    | cons u0 us0 =>
      rw [hs] at heq
      simp only [List.cons_append, List.cons.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      have hagree1 : ∀ v < m, lv'.getD v 0 = lv.getD v 0 := fun v hv => by
        rw [hagree v (lt_of_lt_of_le hv hm), hlv2_agree v hv]
      have h1 := hsib.2.2.2 u0 us0 hs lv' (le_trans hm hlen) hAll hagree1
      have hroot_lv' : lv'.getD root 0 ≤ base + d := by rw [hagree root hroot]; exact hroot_lv
      have hstep := chainOr_level_append_single H u0 root lv'.length us0 lv' rfl
        (lt_of_lt_of_le hroot hlen) h1.1 (by omega) (by omega)
      exact ⟨hstep.1, by rw [hstep.2]; omega⟩

private lemma buildBinTree_props {n : ℕ} (H base : ℕ) :
    ∀ (d : ℕ) (ws : List ℕ) (m : ℕ),
      base + d ≤ H → 1 ≤ ws.length → ws.length ≤ 2 ^ d → (∀ u ∈ ws, u < m) →
      let r := buildBinTree d ws m
      r.1.length = ws.length - 1 ∧
      OR2Good m r.1 ∧
      r.2.1 < m + r.1.length ∧
      r.2.2.length = ws.length ∧
      (∀ idx < ws.length, 2 ≤ ws.length → r.2.2.getD idx [] ≠ []) ∧
      ∀ (s : List (Finset (Fin (2 * n)))) (lv : List ℕ),
        s.length = m → lv.length = m → AllLvLe H lv → (∀ u ∈ ws, lv.getD u 0 ≤ base) →
        AllLvLe H (levelFrom r.1 lv) ∧
        (levelFrom r.1 lv).getD r.2.1 0 ≤ base + d ∧
        (suppFrom r.1 s).getD r.2.1 ∅ = unionSupp s ws ∧
        ∀ idx < ws.length,
          let sib := r.2.2.getD idx []
          SibOk H base d (levelFrom r.1 lv) sib (m + r.1.length) ∧
          unionSupp (suppFrom r.1 s) sib = unionSupp s (ws.eraseIdx idx) := by
  intro d
  induction d with
  | zero =>
    intro ws m hH h1 hle hlt
    have hlen1 : ws.length = 1 := by simp at hle; omega
    obtain ⟨u, rfl⟩ : ∃ u, ws = [u] := by
      cases ws with
      | nil => simp at hlen1
      | cons a tl =>
        cases tl with
        | nil => exact ⟨a, rfl⟩
        | cons _ _ => simp at hlen1
    dsimp only [buildBinTree]
    refine ⟨rfl, or2Good_nil m, by simpa using hlt u List.mem_cons_self, rfl,
      fun idx _ h2 => by simp at h2, fun s lv _ _ hAll hlv0 => ?_⟩
    refine ⟨hAll, ?_, ?_, fun idx hidx => ?_⟩
    · simp only [levelFrom, List.foldl_nil, List.getD_cons_zero]
      have := hlv0 u List.mem_cons_self; omega
    · simp [suppFrom, unionSupp_cons, unionSupp_nil]
    · have hidx0 : idx = 0 := by simp at hidx; omega
      subst hidx0
      refine ⟨⟨by simp, fun v hv => by simp at hv, ?_, fun a as h => by simp at h⟩, ?_⟩
      · intro acc lv' _ hAll' _ _ hacc_lv
        exact ⟨hAll', by simp only [List.getD_cons_zero, chainOr, levelFrom, List.foldl_nil]; omega⟩
      · simp [unionSupp_nil]
  | succ d ih =>
    intro ws m hH h1 hle hlt
    dsimp only [buildBinTree]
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
      refine ⟨rfl, or2Good_nil m, by simpa using hlt u List.mem_cons_self, rfl,
        fun idx _ h2 => by simp at h2, fun s lv _ _ hAll hlv0 => ?_⟩
      refine ⟨hAll, ?_, ?_, fun idx hidx => ?_⟩
      · simp only [levelFrom, List.foldl_nil, List.getD_cons_zero]
        have := hlv0 u List.mem_cons_self; omega
      · simp [suppFrom, unionSupp_cons, unionSupp_nil]
      · have hidx0 : idx = 0 := by simp at hidx; omega
        subst hidx0
        refine ⟨⟨by simp, fun v hv => by simp at hv, ?_, fun a as h => by simp at h⟩, ?_⟩
        · intro acc lv' _ hAll' _ _ hacc_lv
          exact ⟨hAll', by simp only [List.getD_cons_zero, chainOr, levelFrom, List.foldl_nil]; omega⟩
        · simp [unionSupp_nil]
    · rw [if_neg hle1]
      set half := ws.length / 2
      set l1 := ws.take half
      set l2 := ws.drop half
      have hl1_len : l1.length = half := by dsimp only [l1]; rw [List.length_take]; omega
      have hl2_len : l2.length = ws.length - half := by dsimp only [l2]; rw [List.length_drop]
      have hp2 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ]; ring
      have hl1_pos : 1 ≤ l1.length := by omega
      have hl1_le : l1.length ≤ 2 ^ d := by omega
      have hl2_pos : 1 ≤ l2.length := by omega
      have hl2_le : l2.length ≤ 2 ^ d := by omega
      have hl1_lt : ∀ u ∈ l1, u < m := fun u hu => hlt u (List.mem_of_mem_take hu)
      have hl2_lt : ∀ u ∈ l2, u < m := fun u hu => hlt u (List.mem_of_mem_drop hu)
      have h1r := ih l1 m (by omega) hl1_pos hl1_le hl1_lt
      set r1 := buildBinTree d l1 m
      set m1 := m + r1.1.length
      have hl2_lt1 : ∀ u ∈ l2, u < m1 := fun u hu => by have := hl2_lt u hu; omega
      have h2r := ih l2 m1 (by omega) hl2_pos hl2_le hl2_lt1
      set r2 := buildBinTree d l2 m1
      set m2 := m1 + r2.1.length
      set gs := r1.1 ++ r2.1 ++ [(⟨GateOp.or, [r1.2.1, r2.2.1]⟩ : Gate)]
      set sibs := r1.2.2.map (fun s => s ++ [r2.2.1]) ++ r2.2.2.map (fun s => s ++ [r1.2.1])
      have hgs_len : gs.length = ws.length - 1 := by
        dsimp only [gs]; simp [h1r.1, h2r.1]; omega
      have hgood : OR2Good m gs := by
        dsimp only [gs]
        apply or2Good_append (or2Good_append h1r.2.1 h2r.2.1)
        apply or2Good_single
        · rw [List.length_append]; have := h1r.2.2.1; omega
        · rw [List.length_append]; have := h2r.2.2.1; omega
      have hm2_lt : m2 < m + gs.length := by
        dsimp only [gs, m2, m1]; simp; omega
      have hsibs_len : sibs.length = ws.length := by
        dsimp only [sibs]; simp [h1r.2.2.2.1, h2r.2.2.2.1]; omega
      have hsibs_ne : ∀ idx < ws.length, 2 ≤ ws.length → sibs.getD idx [] ≠ [] := by
        intro idx hidx _
        dsimp only [sibs]
        by_cases hlt1 : idx < l1.length
        · have hidx1 : idx < (r1.2.2.map (fun s => s ++ [r2.2.1])).length := by simp [h1r.2.2.2.1, hlt1]
          rw [getD_append_left _ _ _ _ hidx1, getD_map_of_lt _ _ _ [] [] (by rw [h1r.2.2.2.1]; exact hlt1)]
          simp
        · have hge1 : (r1.2.2.map (fun s => s ++ [r2.2.1])).length ≤ idx := by simp [h1r.2.2.2.1]; omega
          rw [getD_append_right _ _ _ _ hge1,
            getD_map_of_lt _ _ _ [] [] (by simp [h1r.2.2.2.1, h2r.2.2.2.1]; omega)]
          simp
      refine ⟨hgs_len, hgood, hm2_lt, hsibs_len, hsibs_ne, fun s lv hs hlv hAll hlv0 => ?_⟩
      have h1s := h1r.2.2.2.2.2 s lv hs hlv hAll (fun u hu => hlv0 u (List.mem_of_mem_take hu))
      set s1 := suppFrom r1.1 s
      set lv1 := levelFrom r1.1 lv
      have hs1_len : s1.length = m1 := by rw [length_suppFrom, hs]
      have hlv1_len : lv1.length = m1 := by rw [length_levelFrom, hlv]
      have hl2_lv : ∀ u ∈ l2, lv1.getD u 0 ≤ base := fun u hu => by
        rw [getD_levelFrom_lt r1.1 lv u (by rw [hlv]; exact hl2_lt u hu)]
        exact hlv0 u (List.mem_of_mem_drop hu)
      have h2s := h2r.2.2.2.2.2 s1 lv1 hs1_len hlv1_len h1s.1 hl2_lv
      set s2 := suppFrom r2.1 s1
      set lv2 := levelFrom r2.1 lv1
      have hs2_len : s2.length = m2 := by rw [length_suppFrom, hs1_len]
      have hlv2_len : lv2.length = m2 := by rw [length_levelFrom, hlv1_len]
      have hr1_lv : lv2.getD r1.2.1 0 ≤ base + d := by
        rw [getD_levelFrom_lt r2.1 lv1 r1.2.1 (by rw [hlv1_len]; exact h1r.2.2.1)]
        exact h1s.2.1
      have hr2_lv : lv2.getD r2.2.1 0 ≤ base + d := h2s.2.1
      set s3 := suppFrom gs s
      set lv3 := levelFrom gs lv
      have hs3_eq : s3 = suppFrom [⟨GateOp.or, [r1.2.1, r2.2.1]⟩] s2 := by
        dsimp only [s3, gs, s2, s1]; rw [suppFrom_append, suppFrom_append]
      have hlv3_eq : lv3 = levelFrom [⟨GateOp.or, [r1.2.1, r2.2.1]⟩] lv2 := by
        dsimp only [lv3, gs, lv2, lv1]; rw [levelFrom_append, levelFrom_append]
      have hAll3 : AllLvLe H lv3 := by
        rw [hlv3_eq]; exact allLvLe_or2 h2s.1 (by omega) (by omega)
      have hm2_lv : lv3.getD m2 0 ≤ base + (d + 1) := by
        rw [hlv3_eq, ← hlv2_len, getD_levelFrom_or2]; omega
      have hs1r : s2.getD r1.2.1 ∅ = unionSupp s l1 := by
        rw [getD_suppFrom_lt r2.1 s1 r1.2.1 (by rw [hs1_len]; exact h1r.2.2.1)]
        exact h1s.2.2.1
      have hs2r : s2.getD r2.2.1 ∅ = unionSupp s l2 := by
        rw [h2s.2.2.1]
        exact unionSupp_congr s1 s l2 (fun u hu =>
          getD_suppFrom_lt r1.1 s u (by rw [hs]; exact hl2_lt u hu))
      have hm2_supp : s3.getD m2 ∅ = unionSupp s ws := by
        rw [hs3_eq, ← hs2_len, getD_suppFrom_or2, hs1r, hs2r, ← unionSupp_append, List.take_append_drop]
      have hlv3_m2 : ∀ u < m2, lv3.getD u 0 = lv2.getD u 0 := fun u hu => by
        rw [hlv3_eq, getD_levelFrom_lt _ _ _ (by rw [hlv2_len]; exact hu)]
      have hlv3_m1 : ∀ u < m1, lv3.getD u 0 = lv1.getD u 0 := fun u hu => by
        rw [hlv3_m2 u (by omega), getD_levelFrom_lt r2.1 lv1 u (by rw [hlv1_len]; exact hu)]
      have hs3_m2 : ∀ u < m2, s3.getD u ∅ = s2.getD u ∅ := fun u hu => by
        rw [hs3_eq, getD_suppFrom_lt _ _ _ (by rw [hs2_len]; exact hu)]
      have hs3_m1 : ∀ u < m1, s3.getD u ∅ = s1.getD u ∅ := fun u hu => by
        rw [hs3_m2 u (by omega), getD_suppFrom_lt r2.1 s1 u (by rw [hs1_len]; exact hu)]
      refine ⟨hAll3, hm2_lv, hm2_supp, fun idx hidx => ?_⟩
      by_cases hlt1 : idx < l1.length
      · have hsib_eq : sibs.getD idx [] = r1.2.2.getD idx [] ++ [r2.2.1] := by
          dsimp only [sibs]
          rw [getD_append_left _ _ _ _ (by simp [h1r.2.2.2.1, hlt1]),
            getD_map_of_lt _ _ _ [] [] (by rw [h1r.2.2.2.1]; exact hlt1)]
        dsimp only
        rw [hsib_eq]
        have h1idx := h1s.2.2.2 idx hlt1
        constructor
        · exact sibOk_append_root h1idx.1 (by dsimp only [gs, m1]; simp only [List.length_append, List.length_singleton]; omega)
            (by dsimp only [gs, m2, m1]; simp only [List.length_append, List.length_singleton]; have := h2r.2.2.1; omega)
            (by omega) lv3 hlv3_m1 (by rw [hlv3_m2 r2.2.1 h2r.2.2.1]; exact hr2_lv)
        · rw [unionSupp_append, unionSupp_cons, unionSupp_nil, Finset.union_empty]
          have hc1 : unionSupp s3 (r1.2.2.getD idx []) = unionSupp s1 (r1.2.2.getD idx []) :=
            unionSupp_congr s3 s1 _ (fun u hu => hs3_m1 u (h1idx.1.2.1 u hu))
          rw [hc1, h1idx.2, hs3_m2 r2.2.1 h2r.2.2.1, hs2r, ← unionSupp_append]
          have her : ws.eraseIdx idx = l1.eraseIdx idx ++ l2 := by
            conv_lhs => rw [← List.take_append_drop half ws]
            exact List.eraseIdx_append_of_lt_length hlt1 l2
          rw [her]
      · have hge1 : l1.length ≤ idx := Nat.le_of_not_lt hlt1
        have hidx2 : idx - l1.length < l2.length := by omega
        have hsib_eq : sibs.getD idx [] = r2.2.2.getD (idx - l1.length) [] ++ [r1.2.1] := by
          dsimp only [sibs]
          rw [getD_append_right _ _ _ _ (by simp [h1r.2.2.2.1]; omega)]
          have hsub : idx - (r1.2.2.map (fun s => s ++ [r2.2.1])).length = idx - l1.length := by
            simp [h1r.2.2.2.1]
          rw [hsub, getD_map_of_lt _ _ _ [] [] (by rw [h2r.2.2.2.1]; exact hidx2)]
        dsimp only
        rw [hsib_eq]
        have h2idx := h2s.2.2.2 (idx - l1.length) hidx2
        constructor
        · exact sibOk_append_root h2idx.1 (by dsimp only [gs, m2, m1]; simp; omega)
            (by dsimp only [gs, m2, m1]; simp; have := h1r.2.2.1; omega)
            (by omega) lv3 hlv3_m2 (by rw [hlv3_m2 r1.2.1 (by have := h1r.2.2.1; omega)]; exact hr1_lv)
        · rw [unionSupp_append, unionSupp_cons, unionSupp_nil, Finset.union_empty]
          have hc2 : unionSupp s3 (r2.2.2.getD (idx - l1.length) []) =
              unionSupp s2 (r2.2.2.getD (idx - l1.length) []) :=
            unionSupp_congr s3 s2 _ (fun u hu => hs3_m2 u (h2idx.1.2.1 u hu))
          have hcl2 : unionSupp s1 (l2.eraseIdx (idx - l1.length)) =
              unionSupp s (l2.eraseIdx (idx - l1.length)) :=
            unionSupp_congr s1 s _ (fun u hu =>
              getD_suppFrom_lt r1.1 s u (by rw [hs]; exact hl2_lt u (List.mem_of_mem_eraseIdx hu)))
          rw [hc2, h2idx.2, hcl2, hs3_m2 r1.2.1 (by have := h1r.2.2.1; omega), hs1r,
            Finset.union_comm, ← unionSupp_append]
          have her : ws.eraseIdx idx = l1 ++ l2.eraseIdx (idx - l1.length) := by
            conv_lhs => rw [← List.take_append_drop half ws]
            exact List.eraseIdx_append_of_length_le hge1 l2
          rw [her]

private def buildChainList : List (ℕ × List ℕ) → ℕ → List Gate × List ℕ
  | [], _ => ([], [])
  | (acc, sib) :: rest, m =>
    let r1 := chainOr acc sib m
    let r2 := buildChainList rest (m + r1.1.length)
    (r1.1 ++ r2.1, r1.2 :: r2.2)

private lemma buildChainList_props {n : ℕ} (H base d : ℕ) (m0 : ℕ) (lv0 : List ℕ) :
    ∀ (tasks : List (ℕ × List ℕ)) (m : ℕ),
      m0 ≤ m →
      (∀ p ∈ tasks, p.1 < m0 ∧ SibOk H base d lv0 p.2 m0) →
      let r := buildChainList tasks m
      r.1.length = (tasks.map (fun p => p.2.length)).sum ∧
      OR2Good m r.1 ∧
      r.2.length = tasks.length ∧
      (∀ w ∈ r.2, w < m + r.1.length) ∧
      ∀ (s : List (Finset (Fin (2 * n)))) (lv : List ℕ),
        s.length = m → lv.length = m → AllLvLe H lv →
        (∀ u < m0, lv.getD u 0 = lv0.getD u 0) →
        (∀ p ∈ tasks, lv.getD p.1 0 ≤ base) →
        AllLvLe H (levelFrom r.1 lv) ∧
        ∀ idx < tasks.length,
          (levelFrom r.1 lv).getD (r.2.getD idx 0) 0 ≤ base + d ∧
          (suppFrom r.1 s).getD (r.2.getD idx 0) ∅ =
            s.getD (tasks.getD idx (0, [])).1 ∅ ∪ unionSupp s (tasks.getD idx (0, [])).2 := by
  intro tasks
  induction tasks with
  | nil =>
    intro m _ _
    dsimp only [buildChainList]
    exact ⟨rfl, or2Good_nil m, rfl, fun _ h => by simp at h,
      fun _ _ _ _ hAll _ _ => ⟨hAll, fun _ h => by simp at h⟩⟩
  | cons p rest ih =>
    intro m hm htasks
    dsimp only [buildChainList]
    have hp := htasks p List.mem_cons_self
    have hr1 := chainOr_props (n := n) p.2 p.1 m (lt_of_lt_of_le hp.1 hm)
      (fun u hu => lt_of_lt_of_le (hp.2.2.1 u hu) hm)
    set r1 := chainOr p.1 p.2 m
    have hr2 := ih (m + r1.1.length) (by omega) (fun q hq => htasks q (List.mem_cons_of_mem p hq))
    set r2 := buildChainList rest (m + r1.1.length)
    refine ⟨by simp [hr1.1, hr2.1], or2Good_append hr1.2.1 hr2.2.1, by simp [hr2.2.2.1], ?_,
      fun s lv hs hlv hAll hagree hacc_lv => ?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · rw [List.length_append]; have := hr1.2.2.1; omega
      · rw [List.length_append]; have := hr2.2.2.2.1 w hw'; omega
    · have h1_lv := hp.2.2.2.1 p.1 lv (by rw [hlv]; exact hm) hAll hagree
        (by rw [hlv]; exact lt_of_lt_of_le hp.1 hm) (hacc_lv p List.mem_cons_self)
      rw [hlv] at h1_lv
      have h1_s := hr1.2.2.2 s hs
      set s1 := suppFrom r1.1 s
      set lv1 := levelFrom r1.1 lv
      have hs1_len : s1.length = m + r1.1.length := by rw [length_suppFrom, hs]
      have hlv1_len : lv1.length = m + r1.1.length := by rw [length_levelFrom, hlv]
      have hagree1 : ∀ u < m0, lv1.getD u 0 = lv0.getD u 0 := fun u hu => by
        rw [getD_levelFrom_lt r1.1 lv u (by rw [hlv]; exact lt_of_lt_of_le hu hm), hagree u hu]
      have hacc1 : ∀ q ∈ rest, lv1.getD q.1 0 ≤ base := fun q hq => by
        have hq0 := (htasks q (List.mem_cons_of_mem p hq)).1
        rw [getD_levelFrom_lt r1.1 lv q.1 (by rw [hlv]; exact lt_of_lt_of_le hq0 hm)]
        exact hacc_lv q (List.mem_cons_of_mem p hq)
      have h2 := hr2.2.2.2.2 s1 lv1 hs1_len hlv1_len h1_lv.1 hagree1 hacc1
      rw [levelFrom_append, suppFrom_append]
      refine ⟨h2.1, fun idx hidx => ?_⟩
      cases idx with
      | zero =>
        simp only [List.getD_cons_zero]
        constructor
        · rw [getD_levelFrom_lt r2.1 lv1 r1.2 (by rw [hlv1_len]; exact hr1.2.2.1)]
          exact h1_lv.2
        · rw [getD_suppFrom_lt r2.1 s1 r1.2 (by rw [hs1_len]; exact hr1.2.2.1)]
          exact h1_s
      | succ k =>
        simp only [List.getD_cons_succ]
        have hk : k < rest.length := by simp at hidx; omega
        have h2k := h2.2 k hk
        refine ⟨h2k.1, ?_⟩
        rw [h2k.2]
        have hq := htasks (rest.getD k (0, [])) (List.mem_cons_of_mem p (getD_mem_of_lt rest k (0, []) hk))
        have hacc_s : s1.getD (rest.getD k (0, [])).1 ∅ = s.getD (rest.getD k (0, [])).1 ∅ :=
          getD_suppFrom_lt r1.1 s _ (by rw [hs]; exact lt_of_lt_of_le hq.1 hm)
        have hsib_s : unionSupp s1 (rest.getD k (0, [])).2 = unionSupp s (rest.getD k (0, [])).2 :=
          unionSupp_congr s1 s _ (fun u hu =>
            getD_suppFrom_lt r1.1 s u (by rw [hs]; exact lt_of_lt_of_le (hq.2.2.1 u hu) hm))
        rw [hacc_s, hsib_s]

private def buildChainListHead : List (List ℕ) → ℕ → List Gate × List ℕ
  | [], _ => ([], [])
  | [] :: rest, m =>
    let r2 := buildChainListHead rest m
    (r2.1, 0 :: r2.2)
  | (u :: us) :: rest, m =>
    let r1 := chainOr u us m
    let r2 := buildChainListHead rest (m + r1.1.length)
    (r1.1 ++ r2.1, r1.2 :: r2.2)

private lemma buildChainListHead_props {n : ℕ} (H base d : ℕ) (m0 : ℕ) (lv0 : List ℕ) :
    ∀ (sibs : List (List ℕ)) (m : ℕ),
      m0 ≤ m →
      (∀ sib ∈ sibs, sib ≠ [] ∧ SibOk H base d lv0 sib m0) →
      let r := buildChainListHead sibs m
      r.1.length ≤ sibs.length * d ∧
      OR2Good m r.1 ∧
      r.2.length = sibs.length ∧
      (∀ w ∈ r.2, w < m + r.1.length) ∧
      ∀ (s : List (Finset (Fin (2 * n)))) (lv : List ℕ),
        s.length = m → lv.length = m → AllLvLe H lv →
        (∀ u < m0, lv.getD u 0 = lv0.getD u 0) →
        AllLvLe H (levelFrom r.1 lv) ∧
        ∀ idx < sibs.length,
          (levelFrom r.1 lv).getD (r.2.getD idx 0) 0 ≤ base + d ∧
          (suppFrom r.1 s).getD (r.2.getD idx 0) ∅ = unionSupp s (sibs.getD idx []) := by
  intro sibs
  induction sibs with
  | nil =>
    intro m _ _
    dsimp only [buildChainListHead]
    exact ⟨by simp, or2Good_nil m, rfl, fun _ h => by simp at h,
      fun _ _ _ _ hAll _ => ⟨hAll, fun _ h => by simp at h⟩⟩
  | cons sib rest ih =>
    intro m hm hsibs
    have hhead := hsibs sib List.mem_cons_self
    cases sib with
    | nil => exact absurd rfl hhead.1
    | cons u us =>
      dsimp only [buildChainListHead]
      have hu_lt : u < m := lt_of_lt_of_le (hhead.2.2.1 u List.mem_cons_self) hm
      have hus_lt : ∀ v ∈ us, v < m := fun v hv =>
        lt_of_lt_of_le (hhead.2.2.1 v (List.mem_cons_of_mem u hv)) hm
      have hr1 := chainOr_props (n := n) us u m hu_lt hus_lt
      set r1 := chainOr u us m
      have hr2 := ih (m + r1.1.length) (by omega)
        (fun x hx => hsibs x (List.mem_cons_of_mem _ hx))
      set r2 := buildChainListHead rest (m + r1.1.length)
      have hlen_le : (r1.1 ++ r2.1).length ≤ (rest.length + 1) * d := by
        rw [List.length_append, hr1.1]
        have hd1 : us.length + 1 ≤ d := hhead.2.1
        have h2 := hr2.1
        nlinarith
      refine ⟨hlen_le, or2Good_append hr1.2.1 hr2.2.1, by simp [hr2.2.2.1], ?_,
        fun s lv hs hlv hAll hagree => ?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · rw [List.length_append]; have := hr1.2.2.1; omega
        · rw [List.length_append]; have := hr2.2.2.2.1 w hw'; omega
      · have h1_lv := hhead.2.2.2.2 u us rfl lv (by rw [hlv]; exact hm) hAll hagree
        rw [hlv] at h1_lv
        have h1_s := hr1.2.2.2 s hs
        set s1 := suppFrom r1.1 s
        set lv1 := levelFrom r1.1 lv
        have hs1_len : s1.length = m + r1.1.length := by rw [length_suppFrom, hs]
        have hlv1_len : lv1.length = m + r1.1.length := by rw [length_levelFrom, hlv]
        have hagree1 : ∀ v < m0, lv1.getD v 0 = lv0.getD v 0 := fun v hv => by
          rw [getD_levelFrom_lt r1.1 lv v (by rw [hlv]; exact lt_of_lt_of_le hv hm), hagree v hv]
        have h2 := hr2.2.2.2.2 s1 lv1 hs1_len hlv1_len h1_lv.1 hagree1
        rw [levelFrom_append, suppFrom_append]
        refine ⟨h2.1, fun idx hidx => ?_⟩
        cases idx with
        | zero =>
          simp only [List.getD_cons_zero]
          constructor
          · rw [getD_levelFrom_lt r2.1 lv1 r1.2 (by rw [hlv1_len]; exact hr1.2.2.1)]
            exact h1_lv.2
          · rw [getD_suppFrom_lt r2.1 s1 r1.2 (by rw [hs1_len]; exact hr1.2.2.1), h1_s, unionSupp_cons]
        | succ k =>
          simp only [List.getD_cons_succ]
          have hk : k < rest.length := by simp at hidx; omega
          have h2k := h2.2 k hk
          refine ⟨h2k.1, ?_⟩
          rw [h2k.2]
          have hq := hsibs (rest.getD k []) (List.mem_cons_of_mem _ (getD_mem_of_lt rest k [] hk))
          exact unionSupp_congr s1 s _ (fun v hv =>
            getD_suppFrom_lt r1.1 s v (by rw [hs]; exact lt_of_lt_of_le (hq.2.2.1 v hv) hm))

private lemma unionSupp_evenWires_erase {n : ℕ} (s : List (Finset (Fin (2 * n))))
    (hs : ∀ (w : ℕ) (hw : w < 2 * n), s.getD w ∅ = {⟨w, hw⟩})
    (i : Fin n) :
    s.getD (2 * i.val + 1) ∅ ∪
      unionSupp s ((List.ofFn (fun j : Fin n => 2 * j.val)).eraseIdx i.val) =
    targetSet i Finset.univ := by
  have hodd : s.getD (2 * i.val + 1) ∅ = {oddWire i} := hs (2 * i.val + 1) (by have := i.isLt; omega)
  have hmem_erase : ∀ l : List (Fin n),
      unionSupp s (l.map (fun j => 2 * j.val)) =
        l.toFinset.image (fun j => (⟨2 * j.val, by have := j.isLt; omega⟩ : Fin (2 * n))) := by
    intro l; induction l with
    | nil => simp [unionSupp_nil]
    | cons a tl ih =>
      simp only [List.map_cons, unionSupp_cons, ih, List.toFinset_cons, Finset.image_insert]
      rw [hs (2 * a.val) (by have := a.isLt; omega)]
      ext x; simp
  have hofFn : List.ofFn (fun j : Fin n => 2 * j.val) = (List.finRange n).map (fun j => 2 * j.val) := by
    apply List.ext_getElem <;> simp
  rw [hofFn, eraseIdx_map_eq, hmem_erase, hodd]
  ext l
  simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, List.mem_toFinset, mem_targetSet_iff,
    Finset.mem_univ, true_and]
  constructor
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · exact ⟨i, by simp [oddWire]⟩
    · have hne : j ≠ i := by
        intro heq; subst heq
        rw [List.eraseIdx_eq_take_drop_succ, List.mem_append] at hj
        rcases hj with h1 | h2
        · rw [List.mem_iff_getElem] at h1
          obtain ⟨k, hk, hkeq⟩ := h1
          rw [List.getElem_take, List.getElem_finRange] at hkeq
          have hlt : k < j.val := by rw [List.length_take] at hk; omega
          have := congrArg Fin.val hkeq; dsimp at this; omega
        · rw [List.mem_iff_getElem] at h2
          obtain ⟨k, hk, hkeq⟩ := h2
          rw [List.getElem_drop, List.getElem_finRange] at hkeq
          have := congrArg Fin.val hkeq; dsimp at this; omega
      exact ⟨j, by simp [hne]⟩
  · rintro ⟨j, hv⟩
    by_cases hji : j = i
    · subst hji; left; apply Fin.ext; simp [oddWire] at hv ⊢; exact hv
    · right
      refine ⟨j, ?_, Fin.ext (by simp [hji] at hv; exact hv.symm)⟩
      have hne_val : j.val ≠ i.val := fun h => hji (Fin.ext h)
      rw [List.eraseIdx_eq_take_drop_succ, List.mem_append]
      by_cases hlt : j.val < i.val
      · left; rw [List.mem_iff_getElem]
        refine ⟨j.val, by rw [List.length_take, List.length_finRange]; omega, ?_⟩
        rw [List.getElem_take, List.getElem_finRange]
        exact Fin.ext rfl
      · right; rw [List.mem_iff_getElem]
        refine ⟨j.val - (i.val + 1), by rw [List.length_drop, List.length_finRange]; omega, ?_⟩
        rw [List.getElem_drop, List.getElem_finRange]
        exact Fin.ext (by dsimp; omega)

-- Part 3: Full-word leave-one-out circuit at depth h + 1
private lemma fullword_depth_h1 (n h : ℕ) (hn : 3 ≤ n) (hhi : n < 2 ^ (h + 1)) :
    ∃ C : Circuit,
      (PEqualNP.MetaComplexity.NestedCover.ReadsBack (2 * n) C ∧
        (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
        ∀ b : Bool, ∀ i : Fin n, ∃ w < 2 * n + C.size, ∀ l : Fin (2 * n),
          (C.wires (List.ofFn (fun z : Fin (2 * n) => decide (z = l)))).getD w false =
            decide (∃ j ∈ (Finset.univ : Finset (Fin n)), l.val = 2 * j.val + (if j = i then 1 else 0))) ∧
      (∃ level : ℕ → ℕ, (∀ w < 2 * n, level w = 0) ∧
        ∀ j < C.size, level (2 * n + j) ≤ h + 1 ∧
          ∀ w ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs, level w < level (2 * n + j)) ∧
      C.size + 2 ≤ n * (h + 1) + 2 ^ (h + 1) := by
  let xs : List ℕ := List.ofFn (fun j : Fin n => 2 * j.val)
  have hxs_len : xs.length = n := List.length_ofFn
  have hxs_lt : ∀ u ∈ xs, u < 2 * n := by
    intro u hu
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hu
    have := j.isLt; omega
  have hbt := buildBinTree_props (n := n) (h + 1) 0 (h + 1) xs (2 * n) (by omega)
    (by omega) (by omega) hxs_lt
  set rB := buildBinTree (h + 1) xs (2 * n)
  set mB := 2 * n + rB.1.length
  have hB_sem := hbt.2.2.2.2.2 (initSupp n) (initLevel n) (by simp [initSupp]) (by simp [initLevel])
    (allLvLe_init n (h + 1)) (fun u hu => by simp [initLevel, List.getD, hxs_lt u hu])
  set sB := suppFrom rB.1 (initSupp n)
  set lvB := levelFrom rB.1 (initLevel n)
  have hsB_len : sB.length = mB := by rw [length_suppFrom]; simp [initSupp, mB]
  have hlvB_len : lvB.length = mB := by rw [length_levelFrom]; simp [initLevel, mB]
  let tasks : List (ℕ × List ℕ) :=
    List.ofFn (fun i : Fin n => (2 * i.val + 1, rB.2.2.getD i.val []))
  have htasks_len : tasks.length = n := List.length_ofFn
  have htasks_ok : ∀ p ∈ tasks, p.1 < mB ∧ SibOk (h + 1) 0 (h + 1) lvB p.2 mB := by
    intro p hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    have hilt : 2 * i.val + 1 < 2 * n := by have := i.isLt; omega
    have hi_sem := hB_sem.2.2.2 i.val (by omega)
    exact ⟨by omega, hi_sem.1⟩
  have hcl := buildChainList_props (n := n) (h + 1) 0 (h + 1) mB lvB tasks mB (le_refl mB) htasks_ok
  set rC := buildChainList tasks mB
  have hC_sem := hcl.2.2.2.2 sB lvB hsB_len hlvB_len hB_sem.1 (fun _ _ => rfl) (by
    intro p hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    have hilt : 2 * i.val + 1 < 2 * n := by have := i.isLt; omega
    dsimp only [lvB]
    rw [getD_levelFrom_lt rB.1 (initLevel n) (2 * i.val + 1) (by simp [initLevel, hilt])]
    simp [initLevel, List.getD, hilt])
  let gs := rB.1 ++ rC.1
  let C : Circuit := ⟨gs, 0⟩
  have hgood : OR2Good (2 * n) gs := or2Good_append hbt.2.1 hcl.2.1
  have hAllLv : AllLvLe (h + 1) (levelFrom gs (initLevel n)) := by
    dsimp only [gs]; rw [levelFrom_append]; exact hC_sem.1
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
        decide (∃ j ∈ (Finset.univ : Finset (Fin n)), l.val = 2 * j.val + (if j = i then 1 else 0)) := by
    intro _ i
    have hidx : i.val < tasks.length := by rw [htasks_len]; exact i.isLt
    let w := rC.2.getD i.val 0
    have hw_lt : w < 2 * n + C.size := by
      have hm := hcl.2.2.2.1 w (getD_mem_of_lt rC.2 i.val 0 (by rw [hcl.2.2.1]; exact hidx))
      change w < 2 * n + (rB.1 ++ rC.1).length
      rw [List.length_append]; dsimp only [mB] at hm; omega
    refine ⟨w, hw_lt, fun l => ?_⟩
    change (wiresFrom gs (List.ofFn (fun z : Fin (2 * n) => decide (z = l)))).getD w false = _
    rw [wiresFrom_unit_eq_supp gs hgood l w hw_lt]
    have hsupp_w : (suppFrom gs (initSupp n)).getD w ∅ = targetSet i Finset.univ := by
      dsimp only [gs]
      rw [suppFrom_append]
      have h2 := (hC_sem.2 i.val hidx).2
      rw [h2]
      have htask_i : tasks.getD i.val (0, []) = (2 * i.val + 1, rB.2.2.getD i.val []) := by
        dsimp only [tasks]; exact getD_ofFn _ i.val (0, []) i.isLt
      rw [htask_i]
      have hodd_s : sB.getD (2 * i.val + 1) ∅ = (initSupp n).getD (2 * i.val + 1) ∅ :=
        getD_suppFrom_lt rB.1 (initSupp n) _ (by simp [initSupp]; have := i.isLt; omega)
      have hsib_s := (hB_sem.2.2.2 i.val (by omega)).2
      rw [hodd_s, hsib_s]
      exact unionSupp_evenWires_erase (initSupp n)
        (fun u hu => by dsimp only [initSupp]; exact getD_ofFn _ u ∅ hu) i
    rw [hsupp_w]
    by_cases hmem : l ∈ targetSet i Finset.univ
    · rw [decide_eq_true hmem, decide_eq_true ((mem_targetSet_iff i Finset.univ l).mp hmem)]
    · rw [decide_eq_false hmem, decide_eq_false (fun hx => hmem ((mem_targetSet_iff i Finset.univ l).mpr hx))]
  let level : ℕ → ℕ := fun w => (levelFrom gs (initLevel n)).getD w 0
  have hlv0 : ∀ w < 2 * n, level w = 0 := by
    intro w hw
    dsimp only [level]
    rw [getD_levelFrom_lt gs (initLevel n) w (by simp [initLevel, hw])]
    simp [initLevel, List.getD, hw]
  have hlv_gate : ∀ j < C.size, level (2 * n + j) ≤ h + 1 ∧
      ∀ w ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs, level w < level (2 * n + j) := by
    intro j hj
    constructor
    · exact hAllLv (2 * n + j) (by rw [length_levelFrom]; simp [initLevel]; exact hj)
    · intro w hw
      have hst := levelFrom_strict_aux gs (initLevel n) (by simpa [initLevel] using hgood) j hj w hw
      simpa [level, initLevel] using hst
  have hsize : C.size + 2 ≤ n * (h + 1) + 2 ^ (h + 1) := by
    have hsum_le : (tasks.map (fun p => p.2.length)).sum ≤ n * (h + 1) := by
      have hle_each : ∀ x ∈ tasks.map (fun p => p.2.length), x ≤ h + 1 := by
        intro x hx
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        exact (htasks_ok p hp).2.1
      have h1 : ∀ l : List ℕ, (∀ x ∈ l, x ≤ h + 1) → l.sum ≤ l.length * (h + 1) := by
        intro l; induction l with
        | nil => intro _; simp
        | cons a tl ihl =>
          intro hll
          have ha := hll a List.mem_cons_self
          have htl := ihl (fun x hx => hll x (List.mem_cons_of_mem a hx))
          simp only [List.sum_cons, List.length_cons]
          nlinarith
      have h2 := h1 _ hle_each
      rw [List.length_map, htasks_len] at h2
      exact h2
    have hcs : C.size = rB.1.length + rC.1.length := List.length_append
    rw [hcs, hbt.1, hxs_len, hcl.1]
    omega
  exact ⟨C, ⟨hRB, hOR2, hwire⟩, ⟨level, hlv0, hlv_gate⟩, hsize⟩

-- =====================================================================
-- Section 10: Depth-(h + 2) Linear-Size Blocked Leave-One-Out Circuit
-- =====================================================================


private lemma card_row_le_pow_of_shallow {n d : ℕ} (M : Bool → Fin n → Finset (Fin n)) (C : Circuit)
    (hRB : PEqualNP.MetaComplexity.NestedCover.ReadsBack (2 * n) C)
    (hOR2 : ∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2)
    (hwire : ∀ b i, ∃ w < 2 * n + C.size, ∀ l : Fin (2 * n),
      (C.wires (List.ofFn (fun z : Fin (2 * n) => decide (z = l)))).getD w false =
        decide (∃ j ∈ M b i, l.val = 2 * j.val + (if j = i then 1 else 0)))
    (level : ℕ → ℕ) (hlv0 : ∀ w < 2 * n, level w = 0)
    (hlv_gate : ∀ j < C.size, level (2 * n + j) ≤ d ∧
      ∀ w ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs, level w < level (2 * n + j))
    (b : Bool) (i : Fin n) : (M b i).card ≤ 2 ^ d := by
  have hgood := or2Good_of_makes C hRB hOR2
  obtain ⟨w, hw, hev⟩ := hwire b i
  have hsup_eq : (suppFrom C.gates (initSupp n)).getD w ∅ = targetSet i (M b i) := by
    ext l
    have h1 := wiresFrom_unit_eq_supp C.gates hgood l w hw
    have h2 := hev l
    change (wiresFrom C.gates (List.ofFn (fun z : Fin (2 * n) => decide (z = l)))).getD w false = _ at h2
    rw [h1] at h2
    rw [mem_targetSet_iff]
    constructor
    · intro hl; have ht := decide_eq_true hl; rw [ht] at h2; exact of_decide_eq_true h2.symm
    · intro hr; have ht := decide_eq_true hr; rw [ht] at h2; exact of_decide_eq_true h2
  have hle_lv := supp_card_le_pow_level C hgood level hlv0 (fun j hj => (hlv_gate j hj).2) w hw
  have hlv_le : level w ≤ d := by
    by_cases hlt : w < 2 * n
    · rw [hlv0 w hlt]; exact Nat.zero_le d
    · have hj : w - 2 * n < C.size := by omega
      have heq : 2 * n + (w - 2 * n) = w := by omega
      have := (hlv_gate (w - 2 * n) hj).1
      rwa [heq] at this
  rw [hsup_eq, card_targetSet] at hle_lv
  exact le_trans hle_lv (Nat.pow_le_pow_right (by omega) hlv_le)

private lemma row_cross_card_eq {n : ℕ} (i : Fin n) (hi : i.val < 2 * (n / 2)) :
    (Finset.univ.filter (fun j : Fin n =>
      j.val < 2 * (n / 2) ∧ i.val / 2 ≠ j.val / 2)).card = 2 * (n / 2) - 2 := by
  let A : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => j.val < 2 * (n / 2))
  let B : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => j.val < 2 * (n / 2) ∧ i.val / 2 = j.val / 2)
  have hA : A.card = 2 * (n / 2) := by
    have hbij : A.card = (Finset.univ : Finset (Fin (2 * (n / 2)))).card := by
      refine Finset.card_bij (fun j hj => (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin (2 * (n / 2))))
        (fun _ _ => Finset.mem_univ _)
        (fun j1 _ j2 _ h => Fin.ext (congrArg (fun z : Fin (2 * (n / 2)) => z.val) h))
        (fun x _ => ⟨⟨x.val, lt_of_lt_of_le x.isLt (by omega)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.isLt⟩, Fin.ext rfl⟩)
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have hB : B.card = 2 := by
    let p : Fin (n / 2) := ⟨i.val / 2, by omega⟩
    have hBeq : B = {evVtx p, odVtx p} := by
      ext j
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hj, hdiv⟩
        by_cases hp : j.val % 2 = 0
        · left; exact Fin.ext (by dsimp [evVtx, p]; omega)
        · right; exact Fin.ext (by dsimp [odVtx, p]; omega)
      · rintro (rfl | rfl) <;> simp [evVtx, odVtx, p] <;> omega
    have hne : evVtx (n := n) p ≠ odVtx p := by intro h; have := congrArg Fin.val h; simp [evVtx, odVtx] at this
    rw [hBeq, Finset.card_pair hne]
  have hpart := card_filter_add_not A (fun j : Fin n => i.val / 2 = j.val / 2)
  have h1 : A.filter (fun j : Fin n => i.val / 2 = j.val / 2) = B := by
    ext j; simp [A, B]
  have h2 : A.filter (fun j : Fin n => ¬i.val / 2 = j.val / 2) =
      Finset.univ.filter (fun j : Fin n => j.val < 2 * (n / 2) ∧ i.val / 2 ≠ j.val / 2) := by
    ext j; simp [A]
  rw [h1, h2, hA, hB] at hpart
  omega



private lemma L_lib_1902_depth_h1_lb {n h D : ℕ} (hh : 10 ≤ h)
    (hn_eq : n + 1 = 2 ^ (h + 1)) (hD_hi : n * D ≤ (n / 2).choose 2)
    (P : Fin n → Finset (Fin n)) (hP_self : ∀ i, i ∈ P i)
    (M : Bool → Fin n → Finset (Fin n)) (C : Circuit)
    (hPM : ∀ i, P i ⊆ M false i)
    (hPartA : (n * D) * omitCount (M false) ≤
      8 * (n / 2).choose 2 * (2 * (h + 2) * (2 * C.size + n) + C.size + 2))
    (hPartB : 2 ^ (n * (h + 1)) ≤ 2 ^ C.size * Finset.univ.prod (fun i : Fin n => 2 ^ (h + 1) + 1 - (M false i).card)) :
    D ^ n ≤ 2 ^ C.size * (16 * (h + 1) ^ 2) ^ n := by
  have h2h_ge : 1024 ≤ 2 ^ h := by
    have : 2 ^ 10 ≤ 2 ^ h := Nat.pow_le_pow_right (by omega) hh
    simpa using this
  have h2h1 : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [pow_succ]; ring
  set m := n / 2
  set E := m.choose 2
  set k := n * D
  have hm_eq : m = 2 ^ h - 1 := by dsimp only [m]; omega
  have hn_m : n = 2 * m + 1 := by omega
  have h8E_le_n2 : 8 * E ≤ n * n := by
    have h8E_eq : 8 * E = 4 * m * (m - 1) := by
      dsimp only [E]; rw [Nat.choose_two_right]
      have heven : 2 ∣ m * (m - 1) := by
        rcases Nat.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
        · exact ⟨t * (t + t - 1), by rw [ht]; ring⟩
        · exact ⟨(2 * t + 1) * t, by rw [ht]; simp only [Nat.add_sub_cancel]; ring⟩
      have hdiv := Nat.mul_div_cancel' heven
      linarith
    rw [h8E_eq]
    have h2m : 2 * m ≤ n := by omega
    have h2m1 : 2 * (m - 1) ≤ n := by omega
    calc 4 * m * (m - 1) = (2 * m) * (2 * (m - 1)) := by ring
      _ ≤ n * n := Nat.mul_le_mul h2m h2m1
  have hk_n2 : k ≤ n ^ 2 := by
    calc k ≤ E := hD_hi
      _ ≤ 8 * E := by omega
      _ ≤ n * n := h8E_le_n2
      _ = n ^ 2 := (sq n).symm
  have hD_le_n : D ≤ n := by
    have : n * D ≤ n * n := by rw [← sq]; exact hk_n2
    exact Nat.le_of_mul_le_mul_left this (by omega)
  by_cases hbig : n * (h + 1) ≤ C.size
  · have h1 : 2 ^ (n * (h + 1)) ≤ 2 ^ C.size := Nat.pow_le_pow_right (by omega) hbig
    have hD_lt : D ≤ 2 ^ (h + 1) := by omega
    have h16 : 1 ≤ (16 * (h + 1) ^ 2) ^ n := Nat.one_le_pow _ _ (by positivity)
    calc D ^ n ≤ (2 ^ (h + 1)) ^ n := Nat.pow_le_pow_left hD_lt n
      _ = 2 ^ (n * (h + 1)) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ C.size := h1
      _ = 2 ^ C.size * 1 := (mul_one _).symm
      _ ≤ 2 ^ C.size * (16 * (h + 1) ^ 2) ^ n := Nat.mul_le_mul_left _ h16
  · have hC_lt : C.size < n * (h + 1) := by omega
    have hku_bd : k * omitCount (M false) ≤ 6 * n ^ 3 * (h + 1) ^ 2 := by
      have hB_le : 2 * (h + 2) * (2 * C.size + n) + C.size + 2 ≤ 6 * n * (h + 1) ^ 2 := by
        have h1 : 2 * C.size + n ≤ n * (2 * h + 3) := by
          have : 2 * (n * (h + 1)) + n = n * (2 * h + 3) := by ring
          omega
        have h2 : 2 * (h + 2) * (2 * C.size + n) ≤ 2 * (h + 2) * (n * (2 * h + 3)) :=
          Nat.mul_le_mul_left _ h1
        have h3 : C.size + 2 ≤ n * (h + 2) := by
          have : n * (h + 2) = n * (h + 1) + n := by ring
          omega
        have h4 : 2 * (h + 2) * (2 * h + 3) + (h + 2) ≤ 6 * (h + 1) ^ 2 := by
          have hdiff : 6 * (h + 1) ^ 2 = (2 * (h + 2) * (2 * h + 3) + (h + 2)) + (2 * h * (h - 2) + h - 8) := by
            have hge : 2 ≤ h := by omega
            have h2h : 8 ≤ 2 * h * (h - 2) + h := by
              have : 2 * 10 * 8 ≤ 2 * h * (h - 2) := Nat.mul_le_mul (by omega) (by omega)
              omega
            zify [hge, h2h]; ring
          omega
        calc 2 * (h + 2) * (2 * C.size + n) + C.size + 2
            = 2 * (h + 2) * (2 * C.size + n) + (C.size + 2) := by omega
          _ ≤ 2 * (h + 2) * (n * (2 * h + 3)) + n * (h + 2) := Nat.add_le_add h2 h3
          _ = n * (2 * (h + 2) * (2 * h + 3) + (h + 2)) := by ring
          _ ≤ n * (6 * (h + 1) ^ 2) := Nat.mul_le_mul_left n h4
          _ = 6 * n * (h + 1) ^ 2 := by ring
      calc k * omitCount (M false)
          ≤ 8 * E * (2 * (h + 2) * (2 * C.size + n) + C.size + 2) := hPartA
        _ ≤ (n * n) * (6 * n * (h + 1) ^ 2) := Nat.mul_le_mul h8E_le_n2 hB_le
        _ = 6 * n ^ 3 * (h + 1) ^ 2 := by ring
    let spare : Fin n → ℕ := fun i => 2 ^ (h + 1) + 1 - (M false i).card
    have hspare_i : ∀ i : Fin n, i.val < 2 * m →
        spare i ≤ 4 +
          (Finset.univ.filter (fun j : Fin n =>
            i.val < 2 * m ∧ j.val < 2 * m ∧ i.val / 2 ≠ j.val / 2 ∧ j ∉ M false i)).card := by
      intro i hi
      let Cross := Finset.univ.filter (fun j : Fin n => j.val < 2 * m ∧ i.val / 2 ≠ j.val / 2)
      have hCc : Cross.card = 2 * m - 2 := row_cross_card_eq i hi
      have hfeq : Finset.univ.filter (fun j : Fin n =>
          i.val < 2 * m ∧ j.val < 2 * m ∧ i.val / 2 ≠ j.val / 2 ∧ j ∉ M false i) =
          Cross.filter (fun j => j ∉ M false i) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Cross, hi]; tauto
      rw [hfeq]
      have hpart := card_filter_add_not Cross (fun j => j ∈ M false i)
      have hin_le : (Cross.filter (fun j => j ∈ M false i)).card + 1 ≤ (M false i).card := by
        have hsub : insert i (Cross.filter (fun j => j ∈ M false i)) ⊆ M false i := by
          intro j hj
          rcases Finset.mem_insert.mp hj with hji | hj'
          · rw [hji]; exact hPM i (hP_self i)
          · exact (Finset.mem_filter.mp hj').2
        have hi_not : i ∉ Cross.filter (fun j => j ∈ M false i) := by
          intro hm; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2.2 rfl
        calc (Cross.filter (fun j => j ∈ M false i)).card + 1
            = (insert i (Cross.filter (fun j => j ∈ M false i))).card := (Finset.card_insert_of_notMem hi_not).symm
          _ ≤ (M false i).card := Finset.card_le_card hsub
      dsimp only [spare]; omega
    have hspare_hi : ∀ i : Fin n, ¬i.val < 2 * m → spare i ≤ 2 ^ (h + 1) := by
      intro i _
      have h1 : 1 ≤ (M false i).card := Finset.card_pos.mpr ⟨i, hPM i (hP_self i)⟩
      dsimp only [spare]; omega
    have hspare_sum : Finset.univ.sum spare ≤ 5 * n + omitCount (M false) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n)) (fun i => i.val < 2 * m)]
      set c1 := (Finset.univ.filter (fun i : Fin n => i.val < 2 * m)).card
      set c2 := (Finset.univ.filter (fun i : Fin n => ¬i.val < 2 * m)).card
      have hc12 : c1 + c2 = n := by
        have := card_filter_add_not (Finset.univ : Finset (Fin n)) (fun i => i.val < 2 * m)
        simpa [c1, c2] using this
      have hc2_eq : c2 = 1 := by
        have hfeq : Finset.univ.filter (fun i : Fin n => ¬i.val < 2 * m) = {⟨2 * m, by omega⟩} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro h; have hi := i.isLt; exact Fin.ext (by dsimp; omega)
          · intro h; rw [h]; simp
        dsimp only [c2]; rw [hfeq, Finset.card_singleton]
      have hL : (Finset.univ.filter (fun i : Fin n => i.val < 2 * m)).sum spare ≤ 4 * c1 + omitCount (M false) := by
        calc (Finset.univ.filter (fun i : Fin n => i.val < 2 * m)).sum spare
            ≤ (Finset.univ.filter (fun i : Fin n => i.val < 2 * m)).sum (fun i => 4 +
                (Finset.univ.filter (fun j : Fin n =>
                  i.val < 2 * m ∧ j.val < 2 * m ∧ i.val / 2 ≠ j.val / 2 ∧ j ∉ M false i)).card) :=
              Finset.sum_le_sum fun i hi => hspare_i i (Finset.mem_filter.mp hi).2
          _ = 4 * c1 + (Finset.univ.filter (fun i : Fin n => i.val < 2 * m)).sum (fun i =>
                (Finset.univ.filter (fun j : Fin n =>
                  i.val < 2 * m ∧ j.val < 2 * m ∧ i.val / 2 ≠ j.val / 2 ∧ j ∉ M false i)).card) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ 4 * c1 + omitCount (M false) := Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.subset_univ _)) _
      have hR : (Finset.univ.filter (fun i : Fin n => ¬i.val < 2 * m)).sum spare ≤ 2 ^ (h + 1) := by
        calc (Finset.univ.filter (fun i : Fin n => ¬i.val < 2 * m)).sum spare
            ≤ (Finset.univ.filter (fun i : Fin n => ¬i.val < 2 * m)).sum (fun _ => 2 ^ (h + 1)) :=
              Finset.sum_le_sum fun i hi => hspare_hi i (Finset.mem_filter.mp hi).2
          _ = c2 * 2 ^ (h + 1) := by rw [Finset.sum_const, smul_eq_mul]
          _ = 2 ^ (h + 1) := by rw [hc2_eq, one_mul]
      exact le_trans (Nat.add_le_add hL hR) (by omega)
    have hkS_le : k * Finset.univ.sum spare ≤ n * (16 * n ^ 2 * (h + 1) ^ 2) := by
      have h11 : 1 ≤ (h + 1) ^ 2 := Nat.one_le_pow 2 (h + 1) (by omega)
      have h5a : 5 * n ^ 3 ≤ 5 * n ^ 3 * (h + 1) ^ 2 := by
        calc 5 * n ^ 3 = 5 * n ^ 3 * 1 := (mul_one _).symm
          _ ≤ 5 * n ^ 3 * (h + 1) ^ 2 := Nat.mul_le_mul_left _ h11
      calc k * Finset.univ.sum spare
          ≤ k * (5 * n + omitCount (M false)) := Nat.mul_le_mul_left k hspare_sum
        _ = 5 * n * k + k * omitCount (M false) := by ring
        _ ≤ 5 * n * n ^ 2 + 6 * n ^ 3 * (h + 1) ^ 2 := Nat.add_le_add (Nat.mul_le_mul_left (5 * n) hk_n2) hku_bd
        _ = 5 * n ^ 3 + 6 * n ^ 3 * (h + 1) ^ 2 := by ring
        _ ≤ 5 * n ^ 3 * (h + 1) ^ 2 + 6 * n ^ 3 * (h + 1) ^ 2 := Nat.add_le_add_right h5a _
        _ = 11 * (n ^ 3 * (h + 1) ^ 2) := by ring
        _ ≤ 16 * (n ^ 3 * (h + 1) ^ 2) := Nat.mul_le_mul_right _ (by omega)
        _ = n * (16 * n ^ 2 * (h + 1) ^ 2) := by ring
    have ham := amgm_nat n spare
    have hmul : (n ^ 3) ^ n * D ^ n ≤ (n ^ 3) ^ n * (2 ^ C.size * (16 * (h + 1) ^ 2) ^ n) := by
      have hstep : (n ^ 3) ^ n * D ^ n ≤ (n * k) ^ n * 2 ^ (n * (h + 1)) := by
        have h1 : n ^ 3 * D = n * k * n := by dsimp only [k]; ring
        have h2 : n ≤ 2 ^ (h + 1) := by omega
        calc (n ^ 3) ^ n * D ^ n = (n ^ 3 * D) ^ n := (mul_pow ..).symm
          _ = (n * k * n) ^ n := by rw [h1]
          _ = (n * k) ^ n * n ^ n := mul_pow ..
          _ ≤ (n * k) ^ n * (2 ^ (h + 1)) ^ n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 n)
          _ = (n * k) ^ n * 2 ^ (n * (h + 1)) := by rw [← pow_mul, mul_comm (h + 1) n]
      calc (n ^ 3) ^ n * D ^ n
          ≤ (n * k) ^ n * 2 ^ (n * (h + 1)) := hstep
        _ ≤ (n * k) ^ n * (2 ^ C.size * Finset.univ.prod spare) := Nat.mul_le_mul_left _ hPartB
        _ = 2 ^ C.size * (k ^ n * (n ^ n * Finset.univ.prod spare)) := by rw [mul_pow]; ring
        _ ≤ 2 ^ C.size * (k ^ n * (Finset.univ.sum spare) ^ n) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ham)
        _ = 2 ^ C.size * (k * Finset.univ.sum spare) ^ n := by rw [← mul_pow]
        _ ≤ 2 ^ C.size * (n * (16 * n ^ 2 * (h + 1) ^ 2)) ^ n :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hkS_le n)
        _ = (n ^ 3) ^ n * (2 ^ C.size * (16 * (h + 1) ^ 2) ^ n) := by
              have : n * (16 * n ^ 2 * (h + 1) ^ 2) = n ^ 3 * (16 * (h + 1) ^ 2) := by ring
              rw [this, mul_pow]; ring
    have hpos3 : 0 < (n ^ 3) ^ n := Nat.pow_pos (Nat.pow_pos (by omega))
    exact Nat.le_of_mul_le_mul_left hmul hpos3

end P3

namespace P4

open PEqualNP.CircuitLowerBounds
open P2
open P3

private lemma opaque_eq {α : Type*} (x : α) : ∃ y, y = x := ⟨x, rfl⟩

-- =====================================================================
-- Section 1: Greedy Proper Coloring of H and Lifting to P = presc H σ
-- =====================================================================

private lemma exists_proper_coloring_H {m B : ℕ} (H : Finset (Fin m × Fin m))
    (hH : H ⊆ pairSet m) (hdeg : ∀ v : Fin m, hDeg H v ≤ B) :
    ∃ col : Fin m → Fin (B + 1), ∀ e ∈ H, col e.1 ≠ col e.2 := by
  have hstep : ∀ k ≤ m, ∃ col : Fin m → Fin (B + 1),
      ∀ e ∈ H, e.1.val < k → e.2.val < k → col e.1 ≠ col e.2 := by
    intro k; induction k with
    | zero => intro _; exact ⟨fun _ => ⟨0, by omega⟩, fun _ _ h1 => by omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨col, hcol⟩ := ih (by omega)
      let v0 : Fin m := ⟨k, by omega⟩
      let nbrs : Finset (Fin m × Fin m) := H.filter (fun e => e.1 = v0 ∨ e.2 = v0)
      let used : Finset (Fin (B + 1)) := nbrs.image (fun e => col (if e.1 = v0 then e.2 else e.1))
      have hcard_lt : used.card < (Finset.univ : Finset (Fin (B + 1))).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        calc used.card ≤ nbrs.card := Finset.card_image_le
          _ = hDeg H v0 := rfl
          _ ≤ B := hdeg v0
          _ < B + 1 := Nat.lt_succ_self B
      obtain ⟨c, _, hc_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
      refine ⟨fun v => if v = v0 then c else col v, fun e heH h1 h2 => ?_⟩
      have hlt : e.1.val < e.2.val := (Finset.mem_filter.mp (hH heH)).2
      by_cases he2 : e.2 = v0
      · have he1_ne : e.1 ≠ v0 := fun h => by rw [h, he2] at hlt; omega
        simp only [he1_ne, he2, ↓reduceIte]
        intro heq
        apply hc_not
        refine Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heH, Or.inr he2⟩, ?_⟩
        simp only [he1_ne, ↓reduceIte]; exact heq
      · have he2_lt : e.2.val < k := by
          have : e.2.val ≠ k := fun h => he2 (Fin.ext h)
          omega
        have he1_lt : e.1.val < k := by omega
        have he1_ne : e.1 ≠ v0 := fun h => by have := congrArg Fin.val h; dsimp [v0] at this; omega
        simp only [he1_ne, he2, ↓reduceIte]
        exact hcol e heH he1_lt he2_lt
  obtain ⟨col, hcol⟩ := hstep m (le_refl m)
  exact ⟨col, fun e heH => hcol e heH e.1.isLt e.2.isLt⟩

private lemma exists_proper_coloring_P {n D e_exp : ℕ} (hD_eq : D = 2 ^ e_exp)
    (H : Finset (Fin (n / 2) × Fin (n / 2))) (hH : H ⊆ pairSet (n / 2))
    (σ : Fin (n / 2) × Fin (n / 2) → Bool)
    (hdeg : ∀ v : Fin (n / 2), hDeg H v ≤ 16 * D) :
    ∃ col : Fin n → Fin (2 ^ (e_exp + 5)),
      ∀ i j : Fin n, i ≠ j → j ∈ presc H σ i → col i ≠ col j := by
  have hD_pos : 1 ≤ D := by rw [hD_eq]; exact Nat.one_le_pow _ 2 (by omega)
  have hK_ge : 16 * D + 1 ≤ 2 ^ (e_exp + 5) := by
    have : 2 ^ (e_exp + 5) = 32 * 2 ^ e_exp := by rw [pow_add]; ring
    rw [this, ← hD_eq]; omega
  obtain ⟨colH, hcolH⟩ := exists_proper_coloring_H H hH hdeg
  let colN : Fin n → Fin (2 ^ (e_exp + 5)) := fun i =>
    if hi : i.val < 2 * (n / 2) then
      ⟨(colH ⟨i.val / 2, by omega⟩).val, lt_of_lt_of_le (colH _).isLt hK_ge⟩
    else ⟨0, by omega⟩
  refine ⟨colN, fun i j hne hj => ?_⟩
  dsimp only [presc] at hj
  rcases Finset.mem_insert.mp hj with rfl | hj'
  · exact absurd rfl hne
  · obtain ⟨e, heH, hij⟩ := (Finset.mem_filter.mp hj').2
    have hcr : (i, j) ∈ crossEdges (n := n) e := by
      dsimp only [crossEdges]; cases hσ : σ e
      · rw [hσ] at hij; exact Finset.mem_union_left _ hij
      · rw [hσ] at hij; exact Finset.mem_union_right _ hij
    have hp := (blockEdges_props e (hH heH)).2.2.2.2 (i, j) hcr
    have hi : i.val < 2 * (n / 2) := hp.1
    have hj2 : j.val < 2 * (n / 2) := hp.2.1
    intro hceq
    have hval : (colH ⟨i.val / 2, by omega⟩).val = (colH ⟨j.val / 2, by omega⟩).val := by
      have := congrArg Fin.val hceq
      dsimp only [colN] at this
      rw [dif_pos hi, dif_pos hj2] at this
      exact this
    have hc_eq : colH ⟨i.val / 2, by omega⟩ = colH ⟨j.val / 2, by omega⟩ := Fin.ext hval
    rcases hp.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hf1 : (⟨i.val / 2, by omega⟩ : Fin (n / 2)) = e.1 := Fin.ext h1
      have hf2 : (⟨j.val / 2, by omega⟩ : Fin (n / 2)) = e.2 := Fin.ext h2
      rw [hf1, hf2] at hc_eq; exact hcolH e heH hc_eq
    · have hf1 : (⟨i.val / 2, by omega⟩ : Fin (n / 2)) = e.2 := Fin.ext h1
      have hf2 : (⟨j.val / 2, by omega⟩ : Fin (n / 2)) = e.1 := Fin.ext h2
      rw [hf1, hf2] at hc_eq; exact hcolH e heH hc_eq.symm

-- =====================================================================
-- Section 2: Dyadic Splitting of Independent Color Classes
-- =====================================================================

private def dyadicSplit {α : Type*} : ℕ → List α → List (ℕ × List α)
  | 0, _ => []
  | L + 1, l =>
      if 2 ^ L ≤ l.length then
        (L, l.take (2 ^ L)) :: dyadicSplit L (l.drop (2 ^ L))
      else
        dyadicSplit L l

private lemma dyadicSplit_props {α : Type*} :
    ∀ (L : ℕ) (l : List α), l.length < 2 ^ L →
      (∀ p ∈ dyadicSplit L l, p.1 < L ∧ p.2.length = 2 ^ p.1) ∧
      ((dyadicSplit L l).map Prod.snd).flatten = l ∧
      (∀ r : ℕ, ((dyadicSplit L l).filter (fun p => decide (p.1 = r))).length ≤ 1) := by
  intro L; induction L with
  | zero =>
    intro l hl
    have hnil : l = [] := by simpa using hl
    subst hnil; simp [dyadicSplit]
  | succ L ih =>
    intro l hl
    have hpow : 2 ^ (L + 1) = 2 ^ L + 2 ^ L := by rw [pow_succ]; ring
    dsimp only [dyadicSplit]
    by_cases hge : 2 ^ L ≤ l.length
    · rw [if_pos hge]
      have hdrop_lt : (l.drop (2 ^ L)).length < 2 ^ L := by rw [List.length_drop]; omega
      obtain ⟨h1, h2, h3⟩ := ih (l.drop (2 ^ L)) hdrop_lt
      refine ⟨?_, ?_, ?_⟩
      · intro p hp; simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact ⟨Nat.lt_succ_self L, by dsimp only; rw [List.length_take]; omega⟩
        · obtain ⟨ha, hb⟩ := h1 p hp; exact ⟨by omega, hb⟩
      · simp only [List.map_cons, List.flatten_cons, h2, List.take_append_drop]
      · intro r
        rw [List.filter_cons]
        by_cases hr : L = r
        · subst hr
          have hemp : (dyadicSplit L (l.drop (2 ^ L))).filter (fun p => decide (p.1 = L)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro p hp; have := (h1 p hp).1; simp; omega
          simp [hemp]
        · simp [hr, h3 r]
    · rw [if_neg hge]
      obtain ⟨h1, h2, h3⟩ := ih l (by omega)
      refine ⟨fun p hp => ⟨by have := (h1 p hp).1; omega, (h1 p hp).2⟩, h2, h3⟩

private lemma sum_pow2_mul_sub_lt : ∀ m : ℕ,
    (Finset.range m).sum (fun r => 2 ^ r * (m - r)) < 2 ^ (m + 1)
  | 0 => by simp
  | m + 1 => by
    have ih := sum_pow2_mul_sub_lt m
    have hgeom : ∀ k : ℕ, (Finset.range k).sum (fun r => 2 ^ r) + 1 = 2 ^ k := by
      intro k; induction k with
      | zero => simp
      | succ k ihk => rw [Finset.sum_range_succ, pow_succ]; omega
    have hsplit : (Finset.range (m + 1)).sum (fun r => 2 ^ r * (m + 1 - r)) =
        (Finset.range m).sum (fun r => 2 ^ r * (m - r)) + (Finset.range (m + 1)).sum (fun r => 2 ^ r) := by
      rw [Finset.sum_range_succ, Nat.add_sub_cancel_left, mul_one,
          Finset.sum_range_succ (fun r => 2 ^ r)]
      have h1 : (Finset.range m).sum (fun r => 2 ^ r * (m + 1 - r)) =
          (Finset.range m).sum (fun r => 2 ^ r * (m - r)) + (Finset.range m).sum (fun r => 2 ^ r) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hrm := Finset.mem_range.mp hr
        have hsub : m + 1 - r = (m - r) + 1 := by omega
        rw [hsub, mul_add, mul_one]
      omega
    rw [hsplit]
    have hg := hgeom (m + 1)
    have hp : 2 ^ (m + 2) = 2 ^ (m + 1) + 2 ^ (m + 1) := by rw [pow_succ]; ring
    omega

private lemma exists_dyadic_indep_chunks {n h e_exp : ℕ}
    (hn_eq : n + 1 = 2 ^ (h + 1)) (he_lt : e_exp + 10 < h)
    (P : Fin n → Finset (Fin n))
    (col : Fin n → Fin (2 ^ (e_exp + 5)))
    (hcol : ∀ i j : Fin n, i ≠ j → j ∈ P i → col i ≠ col j) :
    ∃ chunks : List (ℕ × List (Fin n)),
      (∀ p ∈ chunks, p.1 ≤ h ∧ p.2.length = 2 ^ p.1 ∧ p.2.Nodup ∧
        ∀ i ∈ p.2, ∀ j ∈ p.2, i ≠ j → j ∉ P i) ∧
      ((chunks.map Prod.snd).flatten).Nodup ∧
      (∀ i : Fin n, i ∈ (chunks.map Prod.snd).flatten) ∧
      (chunks.map (fun p => 2 ^ p.1)).sum = n ∧
      (chunks.map (fun p => 2 ^ p.1 * (h + 1 - p.1))).sum ≤ n * (e_exp + 8) := by
  let K := 2 ^ (e_exp + 5)
  let cls : Fin K → List (Fin n) := fun c =>
    (Finset.univ.filter (fun i : Fin n => col i = c)).toList
  have hcls_lt : ∀ c : Fin K, (cls c).length < 2 ^ (h + 1) := fun c => by
    dsimp only [cls]; rw [Finset.length_toList]
    have : (Finset.univ.filter (fun i : Fin n => col i = c)).card ≤ n := by
      calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = n := by rw [Finset.card_univ, Fintype.card_fin]
    omega
  let chunks : List (ℕ × List (Fin n)) :=
    (List.finRange K).flatMap (fun c => dyadicSplit (h + 1) (cls c))
  have hflat_cls : (chunks.map Prod.snd).flatten = (List.finRange K).flatMap cls := by
    have haux : ∀ L : List (Fin K),
        ((L.flatMap (fun c => dyadicSplit (h + 1) (cls c))).map Prod.snd).flatten = L.flatMap cls := by
      intro L; induction L with
      | nil => simp
      | cons c tl ih =>
        simp only [List.flatMap_cons, List.map_append, List.flatten_append, ih,
          (dyadicSplit_props (h + 1) (cls c) (hcls_lt c)).2.1]
    exact haux (List.finRange K)
  have hflat_nd : ((chunks.map Prod.snd).flatten).Nodup := by
    rw [hflat_cls, List.nodup_flatMap]
    refine ⟨fun c _ => Finset.nodup_toList _, ?_⟩
    have hndK : (List.finRange K).Nodup := List.nodup_finRange K
    refine List.Pairwise.imp_of_mem ?_ hndK
    intro c1 _ c2 _ hne i h1 h2
    have hm1 := (Finset.mem_filter.mp (Finset.mem_toList.mp h1)).2
    have hm2 := (Finset.mem_filter.mp (Finset.mem_toList.mp h2)).2
    exact hne (hm1.symm.trans hm2)
  have hflat_mem : ∀ i : Fin n, i ∈ (chunks.map Prod.snd).flatten := by
    intro i
    rw [hflat_cls, List.mem_flatMap]
    exact ⟨col i, List.mem_finRange _, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)⟩
  have hflat_len : ((chunks.map Prod.snd).flatten).length = n := by
    have hto : ((chunks.map Prod.snd).flatten).toFinset = Finset.univ := by
      ext i; simp [hflat_mem i]
    rw [← List.toFinset_card_of_nodup hflat_nd, hto, Finset.card_univ, Fintype.card_fin]
  have hchk_ok : ∀ p ∈ chunks, p.1 ≤ h ∧ p.2.length = 2 ^ p.1 ∧ p.2.Nodup ∧
      ∀ i ∈ p.2, ∀ j ∈ p.2, i ≠ j → j ∉ P i := by
    intro p hp
    obtain ⟨c, _, hpc⟩ := List.mem_flatMap.mp hp
    have hsp := dyadicSplit_props (h + 1) (cls c) (hcls_lt c)
    obtain ⟨hr, hlen⟩ := hsp.1 p hpc
    have hsub_cls : ∀ x ∈ p.2, x ∈ cls c := fun x hx => by
      rw [← hsp.2.1, List.mem_flatten]
      exact ⟨p.2, List.mem_map.mpr ⟨p, hpc, rfl⟩, hx⟩
    have hp_nd : p.2.Nodup := by
      have hnd_all := hflat_nd
      rw [List.nodup_flatten] at hnd_all
      exact hnd_all.1 p.2 (List.mem_map.mpr ⟨p, hp, rfl⟩)
    refine ⟨by omega, hlen, hp_nd, fun i hi j hj hne hji => ?_⟩
    have hc1 := (Finset.mem_filter.mp (Finset.mem_toList.mp (hsub_cls i hi))).2
    have hc2 := (Finset.mem_filter.mp (Finset.mem_toList.mp (hsub_cls j hj))).2
    exact hcol i j hne hji (hc1.trans hc2.symm)
  have hsum_n : (chunks.map (fun p => 2 ^ p.1)).sum = n := by
    calc (chunks.map (fun p => 2 ^ p.1)).sum
        = (chunks.map (fun p => p.2.length)).sum := by
            congr 1; exact List.map_congr_left fun p hp => (hchk_ok p hp).2.1.symm
      _ = ((chunks.map Prod.snd).flatten).length := by rw [List.length_flatten, List.map_map]; rfl
      _ = n := hflat_len
  have hcnt_r : ∀ r : ℕ, (chunks.filter (fun p => decide (p.1 = r))).length ≤ K := by
    intro r
    have haux : ∀ L : List (Fin K),
        ((L.flatMap (fun c => dyadicSplit (h + 1) (cls c))).filter (fun p => decide (p.1 = r))).length ≤ L.length := by
      intro L; induction L with
      | nil => simp
      | cons c tl ih =>
        rw [List.flatMap_cons, List.filter_append, List.length_append, List.length_cons]
        have hc := (dyadicSplit_props (h + 1) (cls c) (hcls_lt c)).2.2 r
        omega
    simpa [chunks] using haux (List.finRange K)
  have hdepth_sum : (chunks.map (fun p => 2 ^ p.1 * (h + 1 - p.1))).sum ≤ n * (e_exp + 8) := by
    set L0 := h - e_exp - 6
    have hL0_eq : h + 1 = L0 + (e_exp + 7) := by dsimp only [L0]; omega
    have hsplit_fn : ∀ (l : List (ℕ × List (Fin n))),
        (l.map (fun p => 2 ^ p.1 * (h + 1 - p.1))).sum ≤
          (l.map (fun p => 2 ^ p.1 * (e_exp + 7))).sum +
          (l.map (fun p => 2 ^ p.1 * (L0 - p.1))).sum := by
      intro l; induction l with
      | nil => simp
      | cons a tl ih =>
        simp only [List.map_cons, List.sum_cons]
        have h1 : a.1 ≤ h + 1 ∨ h + 1 < a.1 := le_or_gt _ _
        have hle : h + 1 - a.1 ≤ (e_exp + 7) + (L0 - a.1) := by omega
        have hmul : 2 ^ a.1 * (h + 1 - a.1) ≤ 2 ^ a.1 * (e_exp + 7) + 2 ^ a.1 * (L0 - a.1) := by
          rw [← mul_add]; exact Nat.mul_le_mul_left _ hle
        omega
    have hpart1 : (chunks.map (fun p => 2 ^ p.1 * (e_exp + 7))).sum = n * (e_exp + 7) := by
      have haux : ∀ (l : List (ℕ × List (Fin n))) (c : ℕ),
          (l.map (fun p => 2 ^ p.1 * c)).sum = (l.map (fun p => 2 ^ p.1)).sum * c := by
        intro l c; induction l with
        | nil => simp
        | cons a tl ih => simp only [List.map_cons, List.sum_cons, ih]; ring
      rw [haux, hsum_n]
    have hpart2 : (chunks.map (fun p => 2 ^ p.1 * (L0 - p.1))).sum ≤ n := by
      have hgroup : ∀ (l : List (ℕ × List (Fin n))),
          (l.map (fun p => 2 ^ p.1 * (L0 - p.1))).sum =
            (Finset.range L0).sum (fun r => (l.filter (fun p => decide (p.1 = r))).length * (2 ^ r * (L0 - r))) := by
        intro l; induction l with
        | nil => simp
        | cons a tl ih =>
          simp only [List.map_cons, List.sum_cons, ih]
          have hstep : (Finset.range L0).sum (fun r => ((a :: tl).filter (fun p => decide (p.1 = r))).length * (2 ^ r * (L0 - r))) =
              (Finset.range L0).sum (fun r => (tl.filter (fun p => decide (p.1 = r))).length * (2 ^ r * (L0 - r))) +
              (Finset.range L0).sum (fun r => if a.1 = r then 2 ^ r * (L0 - r) else 0) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [List.filter_cons]
            by_cases har : a.1 = r <;> simp [har, Nat.add_mul]
          rw [hstep]
          by_cases haL : a.1 < L0
          · rw [Finset.sum_ite_eq (Finset.range L0) a.1 (fun r => 2 ^ r * (L0 - r)),
                if_pos (Finset.mem_range.mpr haL)]; omega
          · have h0 : (Finset.range L0).sum (fun r => if a.1 = r then 2 ^ r * (L0 - r) else 0) = 0 :=
              Finset.sum_eq_zero fun r hr => by
                have hne : a.1 ≠ r := by have := Finset.mem_range.mp hr; omega
                simp [hne]
            have hz : L0 - a.1 = 0 := by omega
            rw [h0, hz, mul_zero, zero_add, add_zero]
      rw [hgroup]
      have h1 : (Finset.range L0).sum (fun r => (chunks.filter (fun p => decide (p.1 = r))).length * (2 ^ r * (L0 - r))) ≤
          K * (Finset.range L0).sum (fun r => 2 ^ r * (L0 - r)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun r _ => Nat.mul_le_mul_right _ (hcnt_r r)
      have h2 := sum_pow2_mul_sub_lt L0
      have h3 : K * 2 ^ (L0 + 1) = 2 ^ h := by
        dsimp only [K, L0]; rw [← pow_add]; congr 1; omega
      have h2h_lt : 2 ^ h ≤ n := by
        have hp : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [pow_succ]; ring
        have hpos : 1 ≤ 2 ^ h := Nat.one_le_pow h 2 (by omega)
        omega
      have hKpos : 0 < K := Nat.pow_pos (by omega)
      have h4 : K * (Finset.range L0).sum (fun r => 2 ^ r * (L0 - r)) < 2 ^ h := by
        rw [← h3]; exact Nat.mul_lt_mul_of_pos_left h2 hKpos
      omega
    calc (chunks.map (fun p => 2 ^ p.1 * (h + 1 - p.1))).sum
        ≤ (chunks.map (fun p => 2 ^ p.1 * (e_exp + 7))).sum +
          (chunks.map (fun p => 2 ^ p.1 * (L0 - p.1))).sum := hsplit_fn chunks
      _ ≤ n * (e_exp + 7) + n := by rw [hpart1]; exact Nat.add_le_add_left hpart2 _
      _ = n * (e_exp + 8) := by ring
  exact ⟨chunks, hchk_ok, hflat_nd, hflat_mem, hsum_n, hdepth_sum⟩

-- =====================================================================
-- Section 3: Even-Wire Helpers, Cyclic Sparse Table & Chunk Tournaments
-- =====================================================================

private def evenWire {n : ℕ} (j : Fin n) : Fin (2 * n) :=
  ⟨2 * j.val, by have := j.isLt; omega⟩

private lemma evenWire_injective {n : ℕ} : Function.Injective (@evenWire n) := by
  intro a b h
  have hv := congrArg Fin.val h
  dsimp only [evenWire] at hv
  exact Fin.ext (by omega)

private def evenSet {n : ℕ} (S : Finset (Fin n)) : Finset (Fin (2 * n)) :=
  S.image evenWire

private lemma evenSet_empty {n : ℕ} : evenSet (∅ : Finset (Fin n)) = ∅ := by
  simp [evenSet]

private lemma evenSet_insert {n : ℕ} (j : Fin n) (S : Finset (Fin n)) :
    evenSet (insert j S) = insert (evenWire j) (evenSet S) := by
  simp [evenSet]

private lemma evenSet_union {n : ℕ} (S T : Finset (Fin n)) :
    evenSet (S ∪ T) = evenSet S ∪ evenSet T := by
  simp [evenSet, Finset.image_union]

private lemma unionSupp_map_even {n : ℕ} (s : List (Finset (Fin (2 * n))))
    (hs : ∀ (w : ℕ) (hw : w < 2 * n), s.getD w ∅ = {⟨w, hw⟩}) :
    ∀ l : List (Fin n), unionSupp s (l.map (fun j => 2 * j.val)) = evenSet l.toFinset
  | [] => by simp [unionSupp_nil, evenSet]
  | a :: tl => by
    simp only [List.map_cons, unionSupp_cons, unionSupp_map_even s hs tl, List.toFinset_cons, evenSet_insert]
    rw [hs (2 * a.val) (by have := a.isLt; omega)]
    ext x; simp [evenWire]

private lemma oddWire_union_evenSet_eq_targetSet {n : ℕ} (i : Fin n) (S : Finset (Fin n)) (hi : i ∈ S) :
    ({oddWire i} : Finset (Fin (2 * n))) ∪ evenSet (S.erase i) = targetSet i S := by
  ext l
  simp only [Finset.mem_union, Finset.mem_singleton, evenSet, Finset.mem_image, Finset.mem_erase,
    mem_targetSet_iff]
  constructor
  · rintro (rfl | ⟨j, ⟨hne, hj⟩, rfl⟩)
    · exact ⟨i, hi, by simp [oddWire]⟩
    · exact ⟨j, hj, by simp [evenWire, hne]⟩
  · rintro ⟨j, hj, hl⟩
    by_cases hji : j = i
    · subst hji; left; apply Fin.ext; simpa [oddWire] using hl
    · right; refine ⟨j, ⟨hji, hj⟩, Fin.ext ?_⟩; simpa [evenWire, hji] using hl.symm

private lemma targetSet_union_evenSet {n : ℕ} (i : Fin n) (T U : Finset (Fin n))
    (hiT : i ∈ T) (hiU : i ∉ U) :
    targetSet i T ∪ evenSet U = targetSet i (T ∪ U) := by
  rw [← oddWire_union_evenSet_eq_targetSet i T hiT,
      ← oddWire_union_evenSet_eq_targetSet i (T ∪ U) (Finset.mem_union_left U hiT),
      Finset.union_assoc, ← evenSet_union]
  congr 2
  ext j; simp only [Finset.mem_union, Finset.mem_erase]
  constructor
  · rintro (⟨hne, hj⟩ | hj)
    · exact ⟨hne, Or.inl hj⟩
    · exact ⟨fun heq => hiU (heq ▸ hj), Or.inr hj⟩
  · rintro ⟨hne, hj | hj⟩
    · exact Or.inl ⟨hne, hj⟩
    · exact Or.inr hj

private lemma sibOk_nil (H base d m : ℕ) (lv : List ℕ) :
    SibOk H base d lv [] m := by
  refine ⟨by simp, fun _ h => by simp at h, ?_, fun _ _ h => by simp at h⟩
  intro acc lv' _ hAll _ _ hacc_lv
  dsimp only [chainOr]
  refine ⟨hAll, ?_⟩
  simp only [levelFrom, List.foldl_nil]; omega

private lemma sibOk_mono {H base d d' m m' : ℕ} {lv lv' : List ℕ} {sib : List ℕ}
    (hsib : SibOk H base d lv sib m) (hd : d ≤ d') (hm : m ≤ m')
    (hagree : ∀ u < m, lv'.getD u 0 = lv.getD u 0) :
    SibOk H base d' lv' sib m' := by
  refine ⟨le_trans hsib.1 hd, fun u hu => lt_of_lt_of_le (hsib.2.1 u hu) hm, ?_, ?_⟩
  · intro acc lv2 hlen hAll hag hacc hlv
    have hag1 : ∀ u < m, lv2.getD u 0 = lv.getD u 0 := fun u hu => by
      rw [hag u (lt_of_lt_of_le hu hm), hagree u hu]
    have h1 := hsib.2.2.1 acc lv2 (le_trans hm hlen) hAll hag1 hacc hlv
    exact ⟨h1.1, by omega⟩
  · intro u us heq lv2 hlen hAll hag
    have hag1 : ∀ v < m, lv2.getD v 0 = lv.getD v 0 := fun v hv => by
      rw [hag v (lt_of_lt_of_le hv hm), hagree v hv]
    have h1 := hsib.2.2.2 u us heq lv2 (le_trans hm hlen) hAll hag1
    exact ⟨h1.1, by omega⟩

private lemma unionSupp_eraseIdx_nodup {n : ℕ} (s : List (Finset (Fin (2 * n))))
    (hs : ∀ (w : ℕ) (hw : w < 2 * n), s.getD w ∅ = {⟨w, hw⟩})
    (X : List (Fin n)) (hnd : X.Nodup) (a : ℕ) (ha : a < X.length) :
    unionSupp s ((X.map (fun j => 2 * j.val)).eraseIdx a) = evenSet (X.toFinset.erase X[a]) := by
  rw [eraseIdx_map_eq, unionSupp_map_even s hs (X.eraseIdx a)]
  congr 1
  ext x
  simp only [List.mem_toFinset, Finset.mem_erase]
  constructor
  · intro hx
    have hmem : x ∈ X := List.mem_of_mem_eraseIdx hx
    refine ⟨?_, hmem⟩
    intro heq; subst heq
    rw [List.eraseIdx_eq_take_drop_succ, List.mem_append] at hx
    rcases hx with h1 | h2
    · obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp h1
      rw [List.getElem_take] at hkeq
      rw [List.length_take] at hk
      have hka : k < a := by omega
      have hkx : k < X.length := lt_trans hka ha
      have huniq := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨k, hkx⟩) (a₂ := ⟨a, ha⟩) hkeq
      have := congrArg Fin.val huniq; dsimp at this; omega
    · obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp h2
      rw [List.getElem_drop] at hkeq
      rw [List.length_drop] at hk
      have hkx : a + 1 + k < X.length := by omega
      have huniq := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨a + 1 + k, hkx⟩) (a₂ := ⟨a, ha⟩) hkeq
      have := congrArg Fin.val huniq; dsimp at this; omega
  · rintro ⟨hne, hx⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
    have hka : k ≠ a := fun h => hne (by subst h; rfl)
    rw [List.eraseIdx_eq_take_drop_succ, List.mem_append]
    by_cases hlt : k < a
    · left; rw [List.mem_iff_getElem]
      exact ⟨k, by rw [List.length_take]; omega, by rw [List.getElem_take]⟩
    · right; rw [List.mem_iff_getElem]
      refine ⟨k - (a + 1), by rw [List.length_drop]; omega, ?_⟩
      rw [List.getElem_drop]; congr 1; omega

-- Cyclic sparse table: one step emits M OR-gates combining a and (a + stride) % M

private def sparseStepGates (M stride : ℕ) (prev : List ℕ) : List Gate :=
  List.ofFn (fun a : Fin M =>
    ⟨GateOp.or, [prev.getD a.val 0, prev.getD ((a.val + stride) % M) 0]⟩)

private lemma sparseStepGates_props {n : ℕ} (H M stride m r0 : ℕ) (hM : 1 ≤ M)
    (prev : List ℕ) (hplen : prev.length = M) (hplt : ∀ w ∈ prev, w < m)
    (hrH : r0 < H) :
    let gs := sparseStepGates M stride prev
    let nextW := List.ofFn (fun a : Fin M => m + a.val)
    gs.length = M ∧ OR2Good m gs ∧ nextW.length = M ∧
    (∀ w ∈ nextW, w < m + M) ∧
    ∀ (s : List (Finset (Fin (2 * n)))) (lv : List ℕ),
      s.length = m → lv.length = m → AllLvLe H lv →
      (∀ w ∈ prev, lv.getD w 0 ≤ r0) →
      AllLvLe H (levelFrom gs lv) ∧
      (∀ a < M, (levelFrom gs lv).getD (nextW.getD a 0) 0 ≤ r0 + 1) ∧
      (∀ a < M, (suppFrom gs s).getD (nextW.getD a 0) ∅ =
        s.getD (prev.getD a 0) ∅ ∪ s.getD (prev.getD ((a + stride) % M) 0) ∅) := by
  dsimp only
  have hglen : (sparseStepGates M stride prev).length = M := List.length_ofFn
  have hnlen : (List.ofFn (fun a : Fin M => m + a.val)).length = M := List.length_ofFn
  have hprev_lt : ∀ i < M, prev.getD i 0 < m := fun i hi =>
    hplt _ (getD_mem_of_lt prev i 0 (by omega))
  have hgood : OR2Good m (sparseStepGates M stride prev) := by
    intro j hj
    rw [hglen] at hj
    dsimp only [sparseStepGates]
    rw [getD_ofFn _ j _ hj]
    refine ⟨rfl, rfl, fun w hw => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact lt_of_lt_of_le (hprev_lt j hj) (Nat.le_add_right m j)
    · exact lt_of_lt_of_le (hprev_lt ((j + stride) % M) (Nat.mod_lt _ (by omega))) (Nat.le_add_right m j)
  refine ⟨hglen, hgood, hnlen, ?_, fun s lv hs hlv hAll hplv => ?_⟩
  · intro w hw
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hw
    have := a.isLt; omega
  · have hstep_all : ∀ k ≤ M,
        let gs_k := (sparseStepGates M stride prev).take k
        AllLvLe H (levelFrom gs_k lv) ∧
        (∀ a < k, (levelFrom gs_k lv).getD (m + a) 0 ≤ r0 + 1) ∧
        (∀ a < k, (suppFrom gs_k s).getD (m + a) ∅ =
          s.getD (prev.getD a 0) ∅ ∪ s.getD (prev.getD ((a + stride) % M) 0) ∅) := by
      intro k; induction k with
      | zero =>
        intro _; dsimp only; simp [levelFrom, hAll]
      | succ k ih =>
        intro hk
        obtain ⟨hA, hL, hS⟩ := ih (by omega)
        have htake : (sparseStepGates M stride prev).take (k + 1) =
            (sparseStepGates M stride prev).take k ++
            [⟨GateOp.or, [prev.getD k 0, prev.getD ((k + stride) % M) 0]⟩] := by
          have hklt : k < (sparseStepGates M stride prev).length := by rw [hglen]; omega
          rw [List.take_succ_eq_append_getElem hklt]
          congr 2; dsimp only [sparseStepGates]; simp
        set gs_k := (sparseStepGates M stride prev).take k
        have hgsk_len : gs_k.length = k := by rw [List.length_take, hglen]; omega
        set s_k := suppFrom gs_k s
        set lv_k := levelFrom gs_k lv
        have hsk_len : s_k.length = m + k := by rw [length_suppFrom, hs, hgsk_len]
        have hlvk_len : lv_k.length = m + k := by rw [length_levelFrom, hlv, hgsk_len]
        have hu_lt : prev.getD k 0 < m := hprev_lt k (by omega)
        have hv_lt : prev.getD ((k + stride) % M) 0 < m := hprev_lt _ (Nat.mod_lt _ (by omega))
        have hu_lv : lv_k.getD (prev.getD k 0) 0 ≤ r0 := by
          rw [getD_levelFrom_lt gs_k lv _ (by omega)]
          exact hplv _ (getD_mem_of_lt prev k 0 (by omega))
        have hv_lv : lv_k.getD (prev.getD ((k + stride) % M) 0) 0 ≤ r0 := by
          rw [getD_levelFrom_lt gs_k lv _ (by omega)]
          exact hplv _ (getD_mem_of_lt prev _ 0 (by rw [hplen]; exact Nat.mod_lt _ (by omega)))
        dsimp only
        rw [htake, levelFrom_append, suppFrom_append]
        have hA' : AllLvLe H lv_k := hA
        have hlv_eq_k : levelFrom (List.take k (sparseStepGates M stride prev)) lv = lv_k := rfl
        have hs_eq_k : suppFrom (List.take k (sparseStepGates M stride prev)) s = s_k := rfl
        rw [hlv_eq_k, hs_eq_k]
        refine ⟨allLvLe_or2 hA' (by omega) (by omega), fun a ha => ?_, fun a ha => ?_⟩
        · by_cases hak : a < k
          · rw [getD_levelFrom_lt _ lv_k (m + a) (by omega)]; exact hL a hak
          · have hae : a = k := by omega
            subst hae; rw [← hlvk_len, getD_levelFrom_or2]; omega
        · by_cases hak : a < k
          · rw [getD_suppFrom_lt _ s_k (m + a) (by omega)]; exact hS a hak
          · have hae : a = k := by omega
            subst hae
            rw [← hsk_len, getD_suppFrom_or2,
                getD_suppFrom_lt gs_k s _ (by omega), getD_suppFrom_lt gs_k s _ (by omega)]
    obtain ⟨hA, hL, hS⟩ := hstep_all M (le_refl M)
    have htM : (sparseStepGates M stride prev).take M = sparseStepGates M stride prev :=
      List.take_of_length_le (by rw [hglen])
    rw [htM] at hA hL hS
    refine ⟨hA, fun a ha => ?_, fun a ha => ?_⟩
    · rw [getD_ofFn _ a 0 ha]; exact hL a ha
    · rw [getD_ofFn _ a 0 ha]; exact hS a ha

private lemma exists_cyclicSparseTable {n : ℕ} (H M r0 : ℕ) (hM : 1 ≤ M)
    (B : ℕ → Finset (Fin (2 * n))) :
    ∀ (K m0 : ℕ) (row0 : List ℕ) (s0 : List (Finset (Fin (2 * n)))) (lv0 : List ℕ),
      r0 + K ≤ H → row0.length = M → (∀ w ∈ row0, w < m0) →
      s0.length = m0 → lv0.length = m0 → AllLvLe H lv0 →
      (∀ a < M, lv0.getD (row0.getD a 0) 0 ≤ r0) →
      (∀ a < M, s0.getD (row0.getD a 0) ∅ = B a) →
      ∃ (gs : List Gate) (tbl : ℕ → List ℕ),
        gs.length = K * M ∧ OR2Good m0 gs ∧
        AllLvLe H (levelFrom gs lv0) ∧
        (∀ k ≤ K, (tbl k).length = M ∧ (∀ w ∈ tbl k, w < m0 + gs.length) ∧
          (∀ a < M, (levelFrom gs lv0).getD ((tbl k).getD a 0) 0 ≤ r0 + k) ∧
          (∀ a < M, (suppFrom gs s0).getD ((tbl k).getD a 0) ∅ =
            (Finset.range (2 ^ k)).biUnion (fun d => B ((a + d) % M)))) := by
  intro K; induction K with
  | zero =>
    intro m0 row0 s0 lv0 _ hrlen hrlt hs0 hlv0 hAll hrlv hrs
    refine ⟨[], fun _ => row0, by simp, or2Good_nil m0, hAll, fun k hk => ?_⟩
    have hk0 : k = 0 := by omega
    subst hk0
    refine ⟨hrlen, fun w hw => by simpa using hrlt w hw,
      fun a ha => by simp only [levelFrom, List.foldl_nil, add_zero]; exact hrlv a ha,
      fun a ha => by
        simp only [suppFrom, List.foldl_nil, pow_zero, Finset.range_one,
          Finset.singleton_biUnion, add_zero, Nat.mod_eq_of_lt ha]
        exact hrs a ha⟩
  | succ K ih =>
    intro m0 row0 s0 lv0 hrK hrlen hrlt hs0 hlv0 hAll hrlv hrs
    obtain ⟨gs1, tbl1, hg1, hgood1, hAll1, htbl1⟩ :=
      ih m0 row0 s0 lv0 (by omega) hrlen hrlt hs0 hlv0 hAll hrlv hrs
    obtain ⟨m1, hm1_eq⟩ := opaque_eq (m0 + gs1.length)
    obtain ⟨s1, hs1_eq⟩ := opaque_eq (suppFrom gs1 s0)
    obtain ⟨lv1, hlv1_eq⟩ := opaque_eq (levelFrom gs1 lv0)
    have hs1_len : s1.length = m1 := by rw [hs1_eq, length_suppFrom, hs0, hm1_eq]
    have hlv1_len : lv1.length = m1 := by rw [hlv1_eq, length_levelFrom, hlv0, hm1_eq]
    have hK := htbl1 K (le_refl K)
    have hprev_lt : ∀ w ∈ tbl1 K, w < m1 := fun w hw => by rw [hm1_eq]; exact hK.2.1 w hw
    have hprev_lv : ∀ w ∈ tbl1 K, lv1.getD w 0 ≤ r0 + K := by
      intro w hw
      obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp hw
      have haM : a < M := by rw [← hK.1]; exact ha
      have hge : (tbl1 K).getD a 0 = (tbl1 K)[a] := getD_eq_getElem_of_lt (tbl1 K) a 0 ha
      rw [← hge, hlv1_eq]; exact hK.2.2.1 a haM
    have hsp := sparseStepGates_props (n := n) H M (2 ^ K) m1 (r0 + K) hM (tbl1 K) hK.1 hprev_lt (by omega)
    obtain ⟨gs2, hgs2_eq⟩ := opaque_eq (sparseStepGates M (2 ^ K) (tbl1 K))
    obtain ⟨rowN, hrowN_eq⟩ := opaque_eq (List.ofFn (fun a : Fin M => m1 + a.val))
    have hsp2 := hsp.2.2.2.2 s1 lv1 hs1_len hlv1_len (by rw [hlv1_eq]; exact hAll1) hprev_lv
    have hm1_le : m1 ≤ m0 + (gs1 ++ gs2).length := by rw [hm1_eq, List.length_append]; omega
    refine ⟨gs1 ++ gs2, fun k => if k ≤ K then tbl1 k else rowN,
      by rw [List.length_append, hg1, hgs2_eq, hsp.1]; ring,
      or2Good_append hgood1 (by rw [← hm1_eq, hgs2_eq]; exact hsp.2.1),
      by rw [levelFrom_append, ← hlv1_eq, hgs2_eq]; exact hsp2.1, fun k hk => ?_⟩
    by_cases hkK : k ≤ K
    · dsimp only; rw [if_pos hkK]
      have hk_p := htbl1 k hkK
      refine ⟨hk_p.1, fun w hw => lt_of_lt_of_le (by rw [hm1_eq]; exact hk_p.2.1 w hw) hm1_le,
        fun a ha => ?_, fun a ha => ?_⟩
      · have hw_lt : (tbl1 k).getD a 0 < m1 := by
          rw [hm1_eq]; exact hk_p.2.1 _ (getD_mem_of_lt _ a 0 (by rw [hk_p.1]; exact ha))
        rw [levelFrom_append, ← hlv1_eq, getD_levelFrom_lt gs2 lv1 _ (by rw [hlv1_len]; exact hw_lt), hlv1_eq]
        exact hk_p.2.2.1 a ha
      · have hw_lt : (tbl1 k).getD a 0 < m1 := by
          rw [hm1_eq]; exact hk_p.2.1 _ (getD_mem_of_lt _ a 0 (by rw [hk_p.1]; exact ha))
        rw [suppFrom_append, ← hs1_eq, getD_suppFrom_lt gs2 s1 _ (by rw [hs1_len]; exact hw_lt), hs1_eq]
        exact hk_p.2.2.2 a ha
    · have hk_eq : k = K + 1 := by omega
      subst hk_eq; dsimp only; rw [if_neg (by omega)]
      refine ⟨by rw [hrowN_eq]; exact hsp.2.2.1,
        fun w hw => by rw [List.length_append, ← Nat.add_assoc, hgs2_eq, hsp.1, ← hm1_eq]; rw [hrowN_eq] at hw; exact hsp.2.2.2.1 w hw,
        fun a ha => ?_, fun a ha => ?_⟩
      · rw [levelFrom_append, ← hlv1_eq, hgs2_eq, hrowN_eq]
        have := hsp2.2.1 a ha; omega
      · rw [suppFrom_append, ← hs1_eq, hgs2_eq, hrowN_eq, hsp2.2.2 a ha, hs1_eq,
            hK.2.2.2 a ha, hK.2.2.2 ((a + 2 ^ K) % M) (Nat.mod_lt _ (by omega))]
        ext x
        simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range]
        constructor
        · rintro (⟨d, hd, hx⟩ | ⟨d, hd, hx⟩)
          · exact ⟨d, by rw [pow_succ]; omega, hx⟩
          · refine ⟨2 ^ K + d, by rw [pow_succ]; omega, ?_⟩
            have hmod : ((a + 2 ^ K) % M + d) % M = (a + (2 ^ K + d)) % M := by
              rw [Nat.mod_add_mod, Nat.add_assoc]
            rwa [← hmod]
        · rintro ⟨d, hd, hx⟩
          by_cases hdK : d < 2 ^ K
          · exact Or.inl ⟨d, hdK, hx⟩
          · right
            refine ⟨d - 2 ^ K, by rw [pow_succ] at hd; omega, ?_⟩
            have hmod : ((a + 2 ^ K) % M + (d - 2 ^ K)) % M = (a + d) % M := by
              rw [Nat.mod_add_mod]; congr 1; omega
            rwa [hmod]

-- Forward block wires: cyclic tournament on M = 2^q micro-blocks

private def fwdBlockSet (M half a : ℕ) : Finset ℕ :=
  (Finset.Ico 1 (if a < half then half + 1 else half)).image (fun d => (a + d) % M)

private lemma fwdBlockSet_props (half : ℕ) (hpos : 1 ≤ half) :
    let M := 2 * half
    (∀ a < M, a ∉ fwdBlockSet M half a) ∧
    (∀ a b : ℕ, a < M → b < M → a ≠ b →
      b ∈ fwdBlockSet M half a ∨ a ∈ fwdBlockSet M half b) := by
  dsimp only
  constructor
  · intro a ha hmem
    obtain ⟨d, hd, heq⟩ := Finset.mem_image.mp hmem
    have hd_lo : 1 ≤ d := (Finset.mem_Ico.mp hd).1
    have hd_hi : d < 2 * half := by
      have := (Finset.mem_Ico.mp hd).2; split_ifs at this <;> omega
    have hlt : a + d < 2 * (2 * half) := by omega
    by_cases hwrap : a + d < 2 * half
    · rw [Nat.mod_eq_of_lt hwrap] at heq; omega
    · have hmod : (a + d) % (2 * half) = a + d - 2 * half := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hmod] at heq; omega
  · intro a b ha hb hne
    let d1 := (b + 2 * half - a) % (2 * half)
    let d2 := (a + 2 * half - b) % (2 * half)
    have hd1_pos : 1 ≤ d1 ∧ d1 < 2 * half ∧ (a + d1) % (2 * half) = b := by
      by_cases hab : a < b
      · have h1 : d1 = b - a := by
          dsimp only [d1]
          have : b + 2 * half - a = 2 * half + (b - a) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [h1]; refine ⟨by omega, by omega, ?_⟩
        have : a + (b - a) = b := by omega
        rw [this, Nat.mod_eq_of_lt hb]
      · have h1 : d1 = b + 2 * half - a := by
          dsimp only [d1]; exact Nat.mod_eq_of_lt (by omega)
        rw [h1]; refine ⟨by omega, by omega, ?_⟩
        have : a + (b + 2 * half - a) = 2 * half + b := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hb]
    have hd2_pos : 1 ≤ d2 ∧ d2 < 2 * half ∧ (b + d2) % (2 * half) = a := by
      by_cases hba : b < a
      · have h2 : d2 = a - b := by
          dsimp only [d2]
          have : a + 2 * half - b = 2 * half + (a - b) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [h2]; refine ⟨by omega, by omega, ?_⟩
        have : b + (a - b) = a := by omega
        rw [this, Nat.mod_eq_of_lt ha]
      · have h2 : d2 = a + 2 * half - b := by
          dsimp only [d2]; exact Nat.mod_eq_of_lt (by omega)
        rw [h2]; refine ⟨by omega, by omega, ?_⟩
        have : b + (a + 2 * half - b) = 2 * half + a := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt ha]
    have hsum : d1 + d2 = 2 * half := by
      by_cases hab : a < b
      · have h1 : d1 = b - a := by
          dsimp only [d1]
          have : b + 2 * half - a = 2 * half + (b - a) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have h2 : d2 = a + 2 * half - b := by dsimp only [d2]; exact Nat.mod_eq_of_lt (by omega)
        omega
      · have h1 : d1 = b + 2 * half - a := by dsimp only [d1]; exact Nat.mod_eq_of_lt (by omega)
        have h2 : d2 = a - b := by
          dsimp only [d2]
          have : a + 2 * half - b = 2 * half + (a - b) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        omega
    by_cases hlt : d1 < half
    · left; refine Finset.mem_image.mpr ⟨d1, Finset.mem_Ico.mpr ⟨hd1_pos.1, ?_⟩, hd1_pos.2.2⟩
      split_ifs <;> omega
    · by_cases hgt : half < d1
      · right; refine Finset.mem_image.mpr ⟨d2, Finset.mem_Ico.mpr ⟨hd2_pos.1, ?_⟩, hd2_pos.2.2⟩
        split_ifs <;> omega
      · have hdeq : d1 = half := by omega
        have hd2eq : d2 = half := by omega
        by_cases ha_h : a < half
        · left; refine Finset.mem_image.mpr ⟨d1, Finset.mem_Ico.mpr ⟨hd1_pos.1, ?_⟩, hd1_pos.2.2⟩
          rw [if_pos ha_h]; omega
        · have hb_h : b < half := by
            have hmod := hd1_pos.2.2
            rw [hdeq] at hmod
            have : (a + half) % (2 * half) = a - half := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              omega
            omega
          right; refine Finset.mem_image.mpr ⟨d2, Finset.mem_Ico.mpr ⟨hd2_pos.1, ?_⟩, hd2_pos.2.2⟩
          rw [if_pos hb_h]; omega

private lemma exists_fwdTailWire {n : ℕ} (H M r0 : ℕ) (hM : 1 ≤ M)
    (B : ℕ → Finset (Fin (2 * n))) (tbl : ℕ → List ℕ)
    (m0 : ℕ) (s0 : List (Finset (Fin (2 * n)))) (lv0 : List ℕ)
    (hs0 : s0.length = m0) (hlv0 : lv0.length = m0) (hAll : AllLvLe H lv0)
    (a : ℕ) :
    ∀ t : ℕ, 1 ≤ t → r0 + t ≤ H →
      (∀ k < t, (tbl k).length = M ∧ (∀ w ∈ tbl k, w < m0) ∧
        (∀ x < M, lv0.getD ((tbl k).getD x 0) 0 ≤ r0 + k) ∧
        (∀ x < M, s0.getD ((tbl k).getD x 0) ∅ =
          (Finset.range (2 ^ k)).biUnion (fun d => B ((x + d) % M)))) →
      ∃ (gs : List Gate) (w : ℕ),
        gs.length = t - 1 ∧ OR2Good m0 gs ∧ w < m0 + gs.length ∧
        AllLvLe H (levelFrom gs lv0) ∧
        (levelFrom gs lv0).getD w 0 ≤ r0 + t ∧
        (suppFrom gs s0).getD w ∅ =
          (Finset.Ico 1 (2 ^ t)).biUnion (fun d => B ((a + d) % M)) := by
  intro t; induction t with
  | zero => intro h; omega
  | succ t ih =>
    intro _ hrt htbl
    by_cases ht0 : t = 0
    · subst ht0
      have h0 := htbl 0 (by omega)
      let w0 := (tbl 0).getD ((a + 1) % M) 0
      have hw0_lt : w0 < m0 := h0.2.1 _ (getD_mem_of_lt _ _ 0 (by rw [h0.1]; exact Nat.mod_lt _ (by omega)))
      refine ⟨[], w0, by simp, or2Good_nil m0, by simpa using hw0_lt, hAll, ?_, ?_⟩
      · have := h0.2.2.1 ((a + 1) % M) (Nat.mod_lt _ (by omega))
        simp only [levelFrom, List.foldl_nil]; dsimp only [w0]; omega
      · simp only [suppFrom, List.foldl_nil, w0, h0.2.2.2 _ (Nat.mod_lt _ (by omega))]
        ext x; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_Ico]
        constructor
        · rintro ⟨d, hd, hx⟩
          have hd0 : d = 0 := by simp at hd; omega
          subst hd0; refine ⟨1, by omega, ?_⟩; simpa [Nat.mod_add_mod] using hx
        · rintro ⟨d, hd, hx⟩
          have hd1 : d = 1 := by omega
          subst hd1; refine ⟨0, by omega, ?_⟩; simpa [Nat.mod_add_mod] using hx
    · obtain ⟨gs1, w1, hg1, hgood1, hw1_lt, hAll1, hw1_lv, hw1_s⟩ :=
        ih (by omega) (by omega) (fun k hk => htbl k (by omega))
      obtain ⟨m1, hm1_eq⟩ := opaque_eq (m0 + gs1.length)
      obtain ⟨s1, hs1_eq⟩ := opaque_eq (suppFrom gs1 s0)
      obtain ⟨lv1, hlv1_eq⟩ := opaque_eq (levelFrom gs1 lv0)
      have hs1_len : s1.length = m1 := by rw [hs1_eq, length_suppFrom, hs0, hm1_eq]
      have hlv1_len : lv1.length = m1 := by rw [hlv1_eq, length_levelFrom, hlv0, hm1_eq]
      have ht_p := htbl t (Nat.lt_succ_self t)
      let w2 := (tbl t).getD ((a + 2 ^ t) % M) 0
      have hw2_lt0 : w2 < m0 := ht_p.2.1 _ (getD_mem_of_lt _ _ 0 (by rw [ht_p.1]; exact Nat.mod_lt _ (by omega)))
      have hw2_lt1 : w2 < m1 := lt_of_lt_of_le hw2_lt0 (by rw [hm1_eq]; exact Nat.le_add_right _ _)
      have hw1_lt1 : w1 < m1 := by rw [hm1_eq]; exact hw1_lt
      have hw2_lv : lv1.getD w2 0 ≤ r0 + t := by
        rw [hlv1_eq, getD_levelFrom_lt gs1 lv0 w2 (by rw [hlv0]; exact hw2_lt0)]
        exact ht_p.2.2.1 _ (Nat.mod_lt _ (by omega))
      have hw2_s : s1.getD w2 ∅ = (Finset.range (2 ^ t)).biUnion (fun d => B (((a + 2 ^ t) % M + d) % M)) := by
        rw [hs1_eq, getD_suppFrom_lt gs1 s0 w2 (by rw [hs0]; exact hw2_lt0)]
        exact ht_p.2.2.2 _ (Nat.mod_lt _ (by omega))
      let g : Gate := ⟨GateOp.or, [w1, w2]⟩
      refine ⟨gs1 ++ [g], m1, by simp [hg1]; omega,
        or2Good_append hgood1 (by rw [← hm1_eq]; exact or2Good_single hw1_lt1 hw2_lt1),
        by simp [hm1_eq],
        by rw [levelFrom_append, ← hlv1_eq]; exact allLvLe_or2 (by rw [hlv1_eq]; exact hAll1) (by rw [hlv1_eq]; omega) (by omega),
        ?_, ?_⟩
      · rw [levelFrom_append, ← hlv1_eq, ← hlv1_len, getD_levelFrom_or2]
        have h1 : lv1.getD w1 0 ≤ r0 + t := by rw [hlv1_eq]; exact hw1_lv
        omega
      · rw [suppFrom_append, ← hs1_eq, ← hs1_len, getD_suppFrom_or2, hw2_s, hs1_eq, hw1_s]
        ext x; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_range]
        constructor
        · rintro (⟨d, hd, hx⟩ | ⟨d, hd, hx⟩)
          · exact ⟨d, ⟨hd.1, lt_of_lt_of_le hd.2 (Nat.pow_le_pow_right (by omega) (by omega))⟩, hx⟩
          · refine ⟨2 ^ t + d, ⟨by have := Nat.one_le_pow t 2 (by omega); omega, by rw [pow_succ]; omega⟩, ?_⟩
            have hmod : ((a + 2 ^ t) % M + d) % M = (a + (2 ^ t + d)) % M := by
              rw [Nat.mod_add_mod, Nat.add_assoc]
            rwa [← hmod]
        · rintro ⟨d, ⟨hd1, hd2⟩, hx⟩
          by_cases hdlt : d < 2 ^ t
          · exact Or.inl ⟨d, ⟨hd1, hdlt⟩, hx⟩
          · right
            refine ⟨d - 2 ^ t, by rw [pow_succ] at hd2; omega, ?_⟩
            have hmod : ((a + 2 ^ t) % M + (d - 2 ^ t)) % M = (a + d) % M := by
              rw [Nat.mod_add_mod]; congr 1; omega
            rwa [hmod]

private lemma exists_allFwdWires {n : ℕ} (H r0 q : ℕ) (hq : 3 ≤ q) (hrH : r0 + q ≤ H)
    (B : ℕ → Finset (Fin (2 * n))) (tbl : ℕ → List ℕ)
    (m0 : ℕ) (s0 : List (Finset (Fin (2 * n)))) (lv0 : List ℕ)
    (hs0 : s0.length = m0) (hlv0 : lv0.length = m0) (hAll : AllLvLe H lv0)
    (htbl : ∀ k ≤ q - 1, (tbl k).length = 2 ^ q ∧ (∀ w ∈ tbl k, w < m0) ∧
      (∀ x < 2 ^ q, lv0.getD ((tbl k).getD x 0) 0 ≤ r0 + k) ∧
      (∀ x < 2 ^ q, s0.getD ((tbl k).getD x 0) ∅ =
        (Finset.range (2 ^ k)).biUnion (fun d => B ((x + d) % 2 ^ q)))) :
    let M := 2 ^ q
    let half := 2 ^ (q - 1)
    ∃ (gs : List Gate) (fwdW : List ℕ),
      gs.length = half * (q - 2) ∧ OR2Good m0 gs ∧
      fwdW.length = M ∧ (∀ w ∈ fwdW, w < m0 + gs.length) ∧
      AllLvLe H (levelFrom gs lv0) ∧
      (∀ a < M, (levelFrom gs lv0).getD (fwdW.getD a 0) 0 ≤ r0 + q - 1) ∧
      (∀ a < M, (suppFrom gs s0).getD (fwdW.getD a 0) ∅ =
        (fwdBlockSet M half a).biUnion B) := by
  let M := 2 ^ q
  let half := 2 ^ (q - 1)
  have hM_eq : M = 2 * half := by
    dsimp only [M, half]
    have : q = (q - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ, mul_comm]
  have hM_pos : 1 ≤ M := Nat.one_le_pow q 2 (by omega)
  have htail : ∀ k ≤ half,
      ∃ (gs : List Gate) (ws : List ℕ),
        gs.length = k * (q - 2) ∧ OR2Good m0 gs ∧
        ws.length = k ∧ (∀ w ∈ ws, w < m0 + gs.length) ∧
        AllLvLe H (levelFrom gs lv0) ∧
        (∀ idx < k, (levelFrom gs lv0).getD (ws.getD idx 0) 0 ≤ r0 + q - 1) ∧
        (∀ idx < k, (suppFrom gs s0).getD (ws.getD idx 0) ∅ =
          (fwdBlockSet M half (half + idx)).biUnion B) := by
    intro k; induction k with
    | zero =>
      intro _
      exact ⟨[], [], by simp, or2Good_nil m0, rfl, fun _ h => by simp at h, hAll,
        fun _ h => by omega, fun _ h => by omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨gs1, ws1, hg1, hgood1, hwl1, hwlt1, hAll1, hwlv1, hws1⟩ := ih (by omega)
      obtain ⟨m1, hm1_eq⟩ := opaque_eq (m0 + gs1.length)
      obtain ⟨s1, hs1_eq⟩ := opaque_eq (suppFrom gs1 s0)
      obtain ⟨lv1, hlv1_eq⟩ := opaque_eq (levelFrom gs1 lv0)
      have hs1_len : s1.length = m1 := by rw [hs1_eq, length_suppFrom, hs0, hm1_eq]
      have hlv1_len : lv1.length = m1 := by rw [hlv1_eq, length_levelFrom, hlv0, hm1_eq]
      have htbl1 : ∀ j < q - 1, (tbl j).length = M ∧ (∀ w ∈ tbl j, w < m1) ∧
          (∀ x < M, lv1.getD ((tbl j).getD x 0) 0 ≤ r0 + j) ∧
          (∀ x < M, s1.getD ((tbl j).getD x 0) ∅ =
            (Finset.range (2 ^ j)).biUnion (fun d => B ((x + d) % M))) := by
        intro j hj
        have hjp := htbl j (by omega)
        refine ⟨hjp.1, fun w hw => lt_of_lt_of_le (hjp.2.1 w hw) (by rw [hm1_eq]; exact Nat.le_add_right _ _),
          fun x hx => ?_, fun x hx => ?_⟩
        · have hwlt := hjp.2.1 _ (getD_mem_of_lt _ x 0 (by rw [hjp.1]; exact hx))
          rw [hlv1_eq, getD_levelFrom_lt gs1 lv0 _ (by rw [hlv0]; exact hwlt)]
          exact hjp.2.2.1 x hx
        · have hwlt := hjp.2.1 _ (getD_mem_of_lt _ x 0 (by rw [hjp.1]; exact hx))
          rw [hs1_eq, getD_suppFrom_lt gs1 s0 _ (by rw [hs0]; exact hwlt)]
          exact hjp.2.2.2 x hx
      obtain ⟨gs2, w2, hg2, hgood2, hw2_lt, hAll2, hw2_lv, hw2_s⟩ :=
        exists_fwdTailWire H M r0 hM_pos B tbl m1 s1 lv1 hs1_len hlv1_len
          (by rw [hlv1_eq]; exact hAll1) (half + k) (q - 1) (by omega) (by omega) htbl1
      have hm1_le : m1 ≤ m0 + (gs1 ++ gs2).length := by rw [hm1_eq, List.length_append]; omega
      refine ⟨gs1 ++ gs2, ws1 ++ [w2],
        by rw [List.length_append, hg1, hg2]; ring_nf; omega,
        or2Good_append hgood1 (by rw [← hm1_eq]; exact hgood2),
        by simp [hwl1], ?_,
        by rw [levelFrom_append, ← hlv1_eq]; exact hAll2,
        fun idx hidx => ?_, fun idx hidx => ?_⟩
      · intro w hw
        rcases List.mem_append.mp hw with h1 | h2
        · exact lt_of_lt_of_le (by rw [hm1_eq]; exact hwlt1 w h1) hm1_le
        · simp only [List.mem_singleton] at h2; subst h2
          rw [List.length_append, ← Nat.add_assoc, ← hm1_eq]; exact hw2_lt
      · by_cases hlt : idx < k
        · rw [getD_append_left ws1 [w2] idx 0 (by omega)]
          have hw_lt : ws1.getD idx 0 < m1 := by
            rw [hm1_eq]; exact hwlt1 _ (getD_mem_of_lt ws1 idx 0 (by omega))
          rw [levelFrom_append, ← hlv1_eq, getD_levelFrom_lt gs2 lv1 _ (by rw [hlv1_len]; exact hw_lt), hlv1_eq]
          exact hwlv1 idx hlt
        · have heq : idx = k := by omega
          rw [heq, getD_append_right ws1 [w2] k 0 (by omega), hwl1, Nat.sub_self, List.getD_cons_zero]
          rw [levelFrom_append, ← hlv1_eq]; omega
      · by_cases hlt : idx < k
        · rw [getD_append_left ws1 [w2] idx 0 (by omega)]
          have hw_lt : ws1.getD idx 0 < m1 := by
            rw [hm1_eq]; exact hwlt1 _ (getD_mem_of_lt ws1 idx 0 (by omega))
          rw [suppFrom_append, ← hs1_eq, getD_suppFrom_lt gs2 s1 _ (by rw [hs1_len]; exact hw_lt), hs1_eq]
          exact hws1 idx hlt
        · have heq : idx = k := by omega
          rw [heq, getD_append_right ws1 [w2] k 0 (by omega), hwl1, Nat.sub_self, List.getD_cons_zero]
          rw [suppFrom_append, ← hs1_eq, hw2_s]
          dsimp only [fwdBlockSet]
          rw [if_neg (by omega)]
          ext x
          simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_Ico]
          constructor
          · rintro ⟨d, hd, hx⟩; exact ⟨_, ⟨d, hd, rfl⟩, hx⟩
          · rintro ⟨_, ⟨d, hd, rfl⟩, hx⟩; exact ⟨d, hd, hx⟩
  obtain ⟨gs, wsTail, hglen, hgood, hwtlen, hwtlt, hAllG, hwtlv, hwts⟩ := htail half (le_refl half)
  let wsHead : List ℕ := List.ofFn (fun a : Fin half => (tbl (q - 1)).getD ((a.val + 1) % M) 0)
  have hwh_len : wsHead.length = half := List.length_ofFn
  have hq1 := htbl (q - 1) (le_refl _)
  refine ⟨gs, wsHead ++ wsTail, hglen, hgood, by rw [List.length_append, hwh_len, hwtlen]; omega, ?_, hAllG,
    fun a ha => ?_, fun a ha => ?_⟩
  · intro w hw
    rcases List.mem_append.mp hw with h1 | h2
    · obtain ⟨a, rfl⟩ := List.mem_ofFn.mp h1
      have hlt0 := hq1.2.1 _ (getD_mem_of_lt (tbl (q - 1)) ((a.val + 1) % M) 0 (by rw [hq1.1]; exact Nat.mod_lt _ hM_pos))
      exact lt_of_lt_of_le hlt0 (Nat.le_add_right _ _)
    · exact hwtlt w h2
  · by_cases ha_h : a < half
    · rw [getD_append_left wsHead wsTail a 0 (by omega)]
      dsimp only [wsHead]; rw [getD_ofFn _ a 0 ha_h]
      have hlt0 := hq1.2.1 _ (getD_mem_of_lt (tbl (q - 1)) ((a + 1) % M) 0 (by rw [hq1.1]; exact Nat.mod_lt _ hM_pos))
      rw [getD_levelFrom_lt gs lv0 _ (by rw [hlv0]; exact hlt0)]
      have h1 := hq1.2.2.1 ((a + 1) % M) (Nat.mod_lt _ hM_pos); dsimp only [M] at h1 ⊢; omega
    · rw [getD_append_right wsHead wsTail a 0 (by omega), hwh_len]
      exact hwtlv (a - half) (by omega)
  · by_cases ha_h : a < half
    · rw [getD_append_left wsHead wsTail a 0 (by omega)]
      dsimp only [wsHead]; rw [getD_ofFn _ a 0 ha_h]
      have hlt0 := hq1.2.1 _ (getD_mem_of_lt (tbl (q - 1)) ((a + 1) % M) 0 (by rw [hq1.1]; exact Nat.mod_lt _ hM_pos))
      rw [getD_suppFrom_lt gs s0 _ (by rw [hs0]; exact hlt0), hq1.2.2.2 _ (Nat.mod_lt _ hM_pos)]
      dsimp only [fwdBlockSet]
      rw [if_pos ha_h]
      ext x; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_Ico]
      constructor
      · rintro ⟨d, hd, hx⟩
        refine ⟨(a + (d + 1)) % M, ⟨d + 1, ⟨by omega, by omega⟩, rfl⟩, ?_⟩
        have hmod : ((a + 1) % M + d) % M = (a + (d + 1)) % M := by
          rw [Nat.mod_add_mod]; congr 1; omega
        rwa [← hmod]
      · rintro ⟨_, ⟨d, ⟨hd1, hd2⟩, rfl⟩, hx⟩
        refine ⟨d - 1, by omega, ?_⟩
        have hmod : ((a + 1) % M + (d - 1)) % M = (a + d) % M := by
          rw [Nat.mod_add_mod]; congr 1; omega
        rwa [hmod]
    · rw [getD_append_right wsHead wsTail a 0 (by omega), hwh_len]
      have hadd : half + (a - half) = a := by omega
      have hres := hwts (a - half) (by omega)
      rwa [hadd] at hres

-- Micro-block wire builder (3 gates per vertex, right-to-left structural recursion)

private def buildBlockWires {n : ℕ} (fwdW : ℕ) : List (Fin n) → ℕ → List Gate × List ℕ × ℕ
  | [], _ => ([], [], 0)
  | [x], m => ([⟨GateOp.or, [2 * x.val + 1, fwdW]⟩], [m], 2 * x.val)
  | x :: y :: rest, m =>
    let r := buildBlockWires fwdW (y :: rest) m
    let m1 := m + r.1.length
    let g_in : Gate := ⟨GateOp.or, [2 * x.val + 1, r.2.2]⟩
    let g_out : Gate := ⟨GateOp.or, [m1, fwdW]⟩
    let g_suff : Gate := ⟨GateOp.or, [2 * x.val, r.2.2]⟩
    (r.1 ++ [g_in, g_out, g_suff], (m1 + 1) :: r.2.1, m1 + 2)

private lemma buildBlockWires_props {n : ℕ} (H fwdW : ℕ) :
    ∀ (blk : List (Fin n)) (m : ℕ),
      1 ≤ blk.length → 2 * n ≤ m → fwdW < m →
      let r := buildBlockWires fwdW blk m
      r.1.length ≤ 3 * blk.length ∧ OR2Good m r.1 ∧
      r.2.1.length = blk.length ∧ (∀ w ∈ r.2.1, w < m + r.1.length) ∧
      r.2.2 < m + r.1.length ∧
      ∀ (s : List (Finset (Fin (2 * n)))) (lv : List ℕ),
        s.length = m → lv.length = m → AllLvLe H lv →
        (∀ (u : ℕ) (hu : u < 2 * n), s.getD u ∅ = {⟨u, hu⟩}) →
        (∀ u < 2 * n, lv.getD u 0 = 0) →
        max (blk.length - 1) (lv.getD fwdW 0) + 1 ≤ H →
        AllLvLe H (levelFrom r.1 lv) ∧
        (levelFrom r.1 lv).getD r.2.2 0 ≤ blk.length - 1 ∧
        (suppFrom r.1 s).getD r.2.2 ∅ = evenSet blk.toFinset ∧
        (∀ t < blk.length,
          (levelFrom r.1 lv).getD (r.2.1.getD t 0) 0 ≤ max (blk.length - 1) (lv.getD fwdW 0) + 1) ∧
        (∀ t (ht : t < blk.length),
          (suppFrom r.1 s).getD (r.2.1.getD t 0) ∅ =
            {oddWire blk[t]} ∪ evenSet (blk.drop (t + 1)).toFinset ∪ s.getD fwdW ∅) := by
  intro blk; induction blk with
  | nil => intro _ h; simp at h
  | cons x tl ih =>
    cases tl with
    | nil =>
      intro m _ h2n hfwd
      dsimp only [buildBlockWires]
      have hx_odd : 2 * x.val + 1 < 2 * n := by have := x.isLt; omega
      have hx_ev : 2 * x.val < 2 * n := by have := x.isLt; omega
      refine ⟨by simp, or2Good_single (by omega) hfwd, rfl,
        fun w hw => by simp only [List.mem_singleton] at hw; subst hw; simp,
        by simp; omega, fun s lv hs hlv hAll hs_init hlv_init hHbd => ?_⟩
      have hlv_odd : lv.getD (2 * x.val + 1) 0 = 0 := hlv_init _ hx_odd
      refine ⟨allLvLe_or2 hAll (by omega) (by omega), ?_, ?_, fun t ht => ?_, fun t ht => ?_⟩
      · rw [getD_levelFrom_lt _ lv _ (by omega), hlv_init _ hx_ev]; simp
      · rw [getD_suppFrom_lt _ s _ (by omega), hs_init _ hx_ev]
        ext z; simp [evenSet, evenWire]
      · have ht0 : t = 0 := by simp at ht; omega
        subst ht0; simp only [List.getD_cons_zero]
        rw [← hlv, getD_levelFrom_or2, hlv_odd]; omega
      · have ht0 : t = 0 := by simp at ht; omega
        subst ht0; simp only [List.getD_cons_zero, List.getElem_cons_zero, List.drop_succ_cons,
          List.drop_nil, List.toFinset_nil, evenSet_empty, Finset.union_empty]
        rw [← hs, getD_suppFrom_or2, hs_init _ hx_odd]; rfl
    | cons y rest =>
      intro m _ h2n hfwd
      have hr := ih m (by simp) h2n hfwd
      dsimp only [buildBlockWires]
      obtain ⟨gs1, hgs1_eq⟩ := opaque_eq (buildBlockWires fwdW (y :: rest) m).1
      obtain ⟨ws1, hws1_eq⟩ := opaque_eq (buildBlockWires fwdW (y :: rest) m).2.1
      obtain ⟨sf1, hsf1_eq⟩ := opaque_eq (buildBlockWires fwdW (y :: rest) m).2.2
      have hlen1 : gs1.length ≤ 3 * (y :: rest).length := by rw [hgs1_eq]; exact hr.1
      have hgood1 : OR2Good m gs1 := by rw [hgs1_eq]; exact hr.2.1
      have hwl1 : ws1.length = (y :: rest).length := by rw [hws1_eq]; exact hr.2.2.1
      have hwlt1 : ∀ w ∈ ws1, w < m + gs1.length := by rw [hws1_eq, hgs1_eq]; exact hr.2.2.2.1
      have hsf1_lt : sf1 < m + gs1.length := by rw [hsf1_eq, hgs1_eq]; exact hr.2.2.2.2.1
      rw [← hgs1_eq, ← hws1_eq, ← hsf1_eq]
      let m1 := m + gs1.length
      have hx_odd : 2 * x.val + 1 < 2 * n := by have := x.isLt; omega
      have hx_ev : 2 * x.val < 2 * n := by have := x.isLt; omega
      let g_in : Gate := ⟨GateOp.or, [2 * x.val + 1, sf1]⟩
      let g_out : Gate := ⟨GateOp.or, [m1, fwdW]⟩
      let g_suff : Gate := ⟨GateOp.or, [2 * x.val, sf1]⟩
      have hgood_3 : OR2Good m1 [g_in, g_out, g_suff] := by
        have h1 : OR2Good m1 [g_in] := or2Good_single (by omega) hsf1_lt
        have h2 : OR2Good (m1 + 1) [g_out] := or2Good_single (by omega) (by omega)
        have h3 : OR2Good (m1 + 2) [g_suff] := or2Good_single (by omega) (by omega)
        have h23 : OR2Good (m1 + 1) ([g_out] ++ [g_suff]) := or2Good_append h2 (by simpa using h3)
        exact or2Good_append h1 (by simpa using h23)
      refine ⟨by simp only [List.length_append, List.length_cons, List.length_nil] at hlen1 ⊢; omega,
        or2Good_append hgood1 hgood_3,
        by simp [hwl1],
        ?_, by simp only [List.length_append, List.length_cons, List.length_nil, m1]; omega,
        fun s lv hs hlv hAll hs_init hlv_init hHbd => ?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · simp only [List.length_append, List.length_cons, List.length_nil, m1]; omega
        · exact lt_of_lt_of_le (hwlt1 w hw') (by simp)
      · have hsem1 := hr.2.2.2.2.2 s lv hs hlv hAll hs_init hlv_init (by simp only [List.length_cons] at hHbd ⊢; omega)
        rw [← hgs1_eq, ← hws1_eq, ← hsf1_eq] at hsem1
        obtain ⟨s1, hs1_eq⟩ := opaque_eq (suppFrom gs1 s)
        obtain ⟨lv1, hlv1_eq⟩ := opaque_eq (levelFrom gs1 lv)
        have hs1_len : s1.length = m1 := by rw [hs1_eq, length_suppFrom, hs]
        have hlv1_len : lv1.length = m1 := by rw [hlv1_eq, length_levelFrom, hlv]
        have hodd_lv : lv1.getD (2 * x.val + 1) 0 = 0 := by
          rw [hlv1_eq, getD_levelFrom_lt gs1 lv _ (by omega), hlv_init _ hx_odd]
        have hev_lv : lv1.getD (2 * x.val) 0 = 0 := by
          rw [hlv1_eq, getD_levelFrom_lt gs1 lv _ (by omega), hlv_init _ hx_ev]
        have hfwd_lv : lv1.getD fwdW 0 = lv.getD fwdW 0 := by
          rw [hlv1_eq, getD_levelFrom_lt gs1 lv fwdW (by omega)]
        have hsf_lv : lv1.getD sf1 0 ≤ (y :: rest).length - 1 := by rw [hlv1_eq]; exact hsem1.2.1
        have hsp3 : [g_in, g_out, g_suff] = ([g_in] ++ [g_out]) ++ [g_suff] := rfl
        -- Compute levels of the 3 appended gates
        obtain ⟨lv2, hlv2_eq⟩ := opaque_eq (levelFrom [g_in] lv1)
        obtain ⟨lv3, hlv3_eq⟩ := opaque_eq (levelFrom [g_out] lv2)
        have hlv2_len : lv2.length = m1 + 1 := by rw [hlv2_eq, length_levelFrom, hlv1_len]; simp
        have hlv3_len : lv3.length = m1 + 2 := by rw [hlv3_eq, length_levelFrom, hlv2_len]; simp
        have hHbd' : rest.length + 1 < H ∧ lv.getD fwdW 0 < H := by
          simp only [List.length_cons] at hHbd; omega
        have hsf_lv' : lv1.getD sf1 0 ≤ rest.length := by
          simp only [List.length_cons] at hsf_lv; omega
        have hAll2 : AllLvLe H lv2 := by
          rw [hlv2_eq]; exact allLvLe_or2 (by rw [hlv1_eq]; exact hsem1.1) (by omega) (by omega)
        have hm1_lv2 : lv2.getD m1 0 ≤ rest.length + 1 := by
          rw [hlv2_eq, ← hlv1_len, getD_levelFrom_or2]; omega
        have hfwd_lv2 : lv2.getD fwdW 0 = lv.getD fwdW 0 := by
          rw [hlv2_eq, getD_levelFrom_lt _ lv1 fwdW (by omega), hfwd_lv]
        have hAll3 : AllLvLe H lv3 := by
          rw [hlv3_eq]; exact allLvLe_or2 hAll2 (by omega) (by omega)
        have hm1p1_lv3 : lv3.getD (m1 + 1) 0 ≤ max ((x :: y :: rest).length - 1) (lv.getD fwdW 0) + 1 := by
          rw [hlv3_eq, ← hlv2_len, getD_levelFrom_or2]; simp only [List.length_cons]; omega
        have hev_lv3 : lv3.getD (2 * x.val) 0 = 0 := by
          rw [hlv3_eq, getD_levelFrom_lt _ lv2 _ (by omega),
              hlv2_eq, getD_levelFrom_lt _ lv1 _ (by omega), hev_lv]
        have hsf_lv3 : lv3.getD sf1 0 ≤ rest.length := by
          rw [hlv3_eq, getD_levelFrom_lt _ lv2 _ (by omega),
              hlv2_eq, getD_levelFrom_lt _ lv1 _ (by omega)]; exact hsf_lv'
        have hAll4 : AllLvLe H (levelFrom [g_suff] lv3) :=
          allLvLe_or2 hAll3 (by omega) (by omega)
        -- Compute supports of the 3 appended gates
        obtain ⟨s2, hs2_eq⟩ := opaque_eq (suppFrom [g_in] s1)
        obtain ⟨s3, hs3_eq⟩ := opaque_eq (suppFrom [g_out] s2)
        have hs2_len : s2.length = m1 + 1 := by rw [hs2_eq, length_suppFrom, hs1_len]; simp
        have hs3_len : s3.length = m1 + 2 := by rw [hs3_eq, length_suppFrom, hs2_len]; simp
        have hodd_s1 : s1.getD (2 * x.val + 1) ∅ = {oddWire x} := by
          rw [hs1_eq, getD_suppFrom_lt gs1 s _ (by omega), hs_init _ hx_odd]; rfl
        have hev_s1 : s1.getD (2 * x.val) ∅ = {evenWire x} := by
          rw [hs1_eq, getD_suppFrom_lt gs1 s _ (by omega), hs_init _ hx_ev]; rfl
        have hfwd_s1 : s1.getD fwdW ∅ = s.getD fwdW ∅ := by
          rw [hs1_eq, getD_suppFrom_lt gs1 s fwdW (by omega)]
        have hsf_s1 : s1.getD sf1 ∅ = evenSet (y :: rest).toFinset := by rw [hs1_eq]; exact hsem1.2.2.1
        have hm1_s2 : s2.getD m1 ∅ = {oddWire x} ∪ evenSet (y :: rest).toFinset := by
          rw [hs2_eq, ← hs1_len, getD_suppFrom_or2, hodd_s1, hsf_s1]
        have hm1p1_s3 : s3.getD (m1 + 1) ∅ = {oddWire x} ∪ evenSet (y :: rest).toFinset ∪ s.getD fwdW ∅ := by
          rw [hs3_eq, ← hs2_len, getD_suppFrom_or2, hm1_s2,
              hs2_eq, getD_suppFrom_lt _ s1 fwdW (by omega), hfwd_s1]
        have hev_s3 : s3.getD (2 * x.val) ∅ = {evenWire x} := by
          rw [hs3_eq, getD_suppFrom_lt _ s2 _ (by omega),
              hs2_eq, getD_suppFrom_lt _ s1 _ (by omega), hev_s1]
        have hsf_s3 : s3.getD sf1 ∅ = evenSet (y :: rest).toFinset := by
          rw [hs3_eq, getD_suppFrom_lt _ s2 _ (by omega),
              hs2_eq, getD_suppFrom_lt _ s1 _ (by omega), hsf_s1]
        have hm1p2_s4 : (suppFrom [g_suff] s3).getD (m1 + 2) ∅ = evenSet (x :: y :: rest).toFinset := by
          rw [← hs3_len, getD_suppFrom_or2, hev_s3, hsf_s3, List.toFinset_cons (a := x), evenSet_insert, Finset.singleton_union]
        have hlv_eq_all : levelFrom (gs1 ++ [g_in, g_out, g_suff]) lv = levelFrom [g_suff] lv3 := by
          rw [levelFrom_append, ← hlv1_eq, hsp3, levelFrom_append, levelFrom_append, ← hlv2_eq, ← hlv3_eq]
        have hs_eq_all : suppFrom (gs1 ++ [g_in, g_out, g_suff]) s = suppFrom [g_suff] s3 := by
          rw [suppFrom_append, ← hs1_eq, hsp3, suppFrom_append, suppFrom_append, ← hs2_eq, ← hs3_eq]
        refine ⟨by rw [hlv_eq_all]; exact hAll4, ?_, ?_, fun t ht => ?_, fun t ht => ?_⟩
        · rw [hlv_eq_all, ← hlv3_len, getD_levelFrom_or2]; simp only [List.length_cons]; omega
        · rw [hs_eq_all]; exact hm1p2_s4
        · cases t with
          | zero =>
            simp only [List.getD_cons_zero]
            rw [hlv_eq_all, getD_levelFrom_lt [g_suff] lv3 (m1 + 1) (by omega)]
            exact hm1p1_lv3
          | succ t' =>
            simp only [List.getD_cons_succ]
            have ht' : t' < (y :: rest).length := by simp at ht ⊢; omega
            have hwlt : ws1.getD t' 0 < m1 := hwlt1 _ (getD_mem_of_lt ws1 t' 0 (by omega))
            rw [levelFrom_append, ← hlv1_eq, getD_levelFrom_lt _ lv1 _ (by omega), hlv1_eq]
            have := hsem1.2.2.2.1 t' ht'; simp at this ⊢; omega
        · cases t with
          | zero =>
            simp only [List.getD_cons_zero, List.getElem_cons_zero, List.drop_succ_cons, List.drop_zero]
            rw [hs_eq_all, getD_suppFrom_lt [g_suff] s3 (m1 + 1) (by omega)]
            exact hm1p1_s3
          | succ t' =>
            simp only [List.getD_cons_succ, List.getElem_cons_succ, List.drop_succ_cons]
            have ht' : t' < (y :: rest).length := by simp at ht ⊢; omega
            have hwlt : ws1.getD t' 0 < m1 := hwlt1 _ (getD_mem_of_lt ws1 t' 0 (by omega))
            rw [suppFrom_append, ← hs1_eq, getD_suppFrom_lt _ s1 _ (by omega), hs1_eq]
            exact hsem1.2.2.2.2 t' ht'

-- Helper: build micro-block root wires T_a for a = 0 .. M - 1

private lemma exists_microBlockRoots {n : ℕ} (H r B : ℕ) (hB : B = 2 ^ r) (hrH : r ≤ H) :
    ∀ (blks : List (List (Fin n))) (m0 : ℕ)
      (s0 : List (Finset (Fin (2 * n)))) (lv0 : List ℕ),
      2 * n ≤ m0 → s0.length = m0 → lv0.length = m0 → AllLvLe H lv0 →
      (∀ (u : ℕ) (hu : u < 2 * n), s0.getD u ∅ = {⟨u, hu⟩}) →
      (∀ u < 2 * n, lv0.getD u 0 = 0) →
      (∀ blk ∈ blks, blk.length = B) →
      ∃ (gs : List Gate) (roots : List ℕ),
        gs.length = blks.length * (B - 1) ∧ OR2Good m0 gs ∧
        roots.length = blks.length ∧ (∀ w ∈ roots, w < m0 + gs.length) ∧
        AllLvLe H (levelFrom gs lv0) ∧
        (∀ a < blks.length, (levelFrom gs lv0).getD (roots.getD a 0) 0 ≤ r) ∧
        (∀ a < blks.length, (suppFrom gs s0).getD (roots.getD a 0) ∅ =
          evenSet (blks.getD a []).toFinset) := by
  intro blks; induction blks with
  | nil =>
    intro m0 s0 lv0 _ _ _ hAll _ _ _
    exact ⟨[], [], by simp, or2Good_nil m0, rfl, fun _ h => by simp at h, hAll,
      fun _ h => by simp at h, fun _ h => by simp at h⟩
  | cons blk rest ih =>
    intro m0 s0 lv0 h2n hs0 hlv0 hAll hs_init hlv_init hblks
    have hblk_len : blk.length = B := hblks blk List.mem_cons_self
    have hB_pos : 1 ≤ B := by rw [hB]; exact Nat.one_le_pow r 2 (by omega)
    let xs : List ℕ := blk.map (fun j => 2 * j.val)
    have hxs_len : xs.length = B := by simp [xs, hblk_len]
    have hxs_lt : ∀ u ∈ xs, u < m0 := by
      intro u hu; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hu; have := j.isLt; omega
    have hbt := buildBinTree_props (n := n) H 0 r xs m0 (by omega)
      (by omega) (by rw [hxs_len, hB]) hxs_lt
    obtain ⟨gs1, hgs1_eq⟩ := opaque_eq (buildBinTree r xs m0).1
    obtain ⟨rt1, hrt1_eq⟩ := opaque_eq (buildBinTree r xs m0).2.1
    have hg1 : gs1.length = B - 1 := by rw [hgs1_eq, hbt.1, hxs_len]
    have hgood1 : OR2Good m0 gs1 := by rw [hgs1_eq]; exact hbt.2.1
    have hrt1_lt : rt1 < m0 + gs1.length := by rw [hrt1_eq, hgs1_eq]; exact hbt.2.2.1
    have hsem1 := hbt.2.2.2.2.2 s0 lv0 hs0 hlv0 hAll (fun u hu => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hu
      have := hlv_init (2 * j.val) (by have := j.isLt; omega); omega)
    rw [← hgs1_eq, ← hrt1_eq] at hsem1
    obtain ⟨m1, hm1_eq⟩ := opaque_eq (m0 + gs1.length)
    obtain ⟨s1, hs1_eq⟩ := opaque_eq (suppFrom gs1 s0)
    obtain ⟨lv1, hlv1_eq⟩ := opaque_eq (levelFrom gs1 lv0)
    have hs1_len : s1.length = m1 := by rw [hs1_eq, length_suppFrom, hs0, hm1_eq]
    have hlv1_len : lv1.length = m1 := by rw [hlv1_eq, length_levelFrom, hlv0, hm1_eq]
    have hs1_init : ∀ (u : ℕ) (hu : u < 2 * n), s1.getD u ∅ = {⟨u, hu⟩} := fun u hu => by
      rw [hs1_eq, getD_suppFrom_lt gs1 s0 u (by omega)]; exact hs_init u hu
    have hlv1_init : ∀ u < 2 * n, lv1.getD u 0 = 0 := fun u hu => by
      rw [hlv1_eq, getD_levelFrom_lt gs1 lv0 u (by omega)]; exact hlv_init u hu
    obtain ⟨gs2, rts2, hg2, hgood2, hrl2, hrlt2, hAll2, hrlv2, hrs2⟩ :=
      ih m1 s1 lv1 (by rw [hm1_eq]; omega) hs1_len hlv1_len (by rw [hlv1_eq]; exact hsem1.1)
        hs1_init hlv1_init (fun b hb => hblks b (List.mem_cons_of_mem blk hb))
    have hm1_le : m1 ≤ m0 + (gs1 ++ gs2).length := by rw [hm1_eq, List.length_append]; omega
    refine ⟨gs1 ++ gs2, rt1 :: rts2,
      by rw [List.length_append, hg1, hg2, List.length_cons]; ring,
      or2Good_append hgood1 (by rw [← hm1_eq]; exact hgood2),
      by simp [hrl2], ?_,
      by rw [levelFrom_append, ← hlv1_eq]; exact hAll2,
      fun a ha => ?_, fun a ha => ?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact lt_of_lt_of_le (by rw [hm1_eq]; exact hrt1_lt) hm1_le
      · rw [List.length_append, ← Nat.add_assoc, ← hm1_eq]; exact hrlt2 w hw'
    · cases a with
      | zero =>
        simp only [List.getD_cons_zero]
        rw [levelFrom_append, ← hlv1_eq, getD_levelFrom_lt gs2 lv1 rt1 (by rw [hlv1_len, hm1_eq]; exact hrt1_lt), hlv1_eq]
        have := hsem1.2.1; omega
      | succ a' =>
        simp only [List.getD_cons_succ]
        rw [levelFrom_append, ← hlv1_eq]; exact hrlv2 a' (by simp at ha; omega)
    · cases a with
      | zero =>
        simp only [List.getD_cons_zero]
        rw [suppFrom_append, ← hs1_eq, getD_suppFrom_lt gs2 s1 rt1 (by rw [hs1_len, hm1_eq]; exact hrt1_lt),
            hs1_eq, hsem1.2.2.1]
        exact unionSupp_map_even s0 hs_init blk
      | succ a' =>
        simp only [List.getD_cons_succ]
        rw [suppFrom_append, ← hs1_eq]; exact hrs2 a' (by simp at ha; omega)

-- Helper: run buildBlockWires over all M micro-blocks

private lemma exists_allBlockWires {n : ℕ} (hn : 0 < n) (H B L : ℕ) (hB : 1 ≤ B) (hBL : B ≤ L - 3) (hLH : L ≤ H) :
    ∀ (pairs : List (List (Fin n) × ℕ)) (m0 : ℕ)
      (s0 : List (Finset (Fin (2 * n)))) (lv0 : List ℕ),
      2 * n ≤ m0 → s0.length = m0 → lv0.length = m0 → AllLvLe H lv0 →
      (∀ (u : ℕ) (hu : u < 2 * n), s0.getD u ∅ = {⟨u, hu⟩}) →
      (∀ u < 2 * n, lv0.getD u 0 = 0) →
      (∀ p ∈ pairs, p.1.length = B ∧ p.2 < m0 ∧ lv0.getD p.2 0 ≤ L - 1) →
      ∃ (gs : List Gate) (inW : List ℕ),
        gs.length ≤ 3 * (pairs.length * B) ∧ OR2Good m0 gs ∧
        inW.length = pairs.length * B ∧ (∀ w ∈ inW, w < m0 + gs.length) ∧
        AllLvLe H (levelFrom gs lv0) ∧
        (∀ a < pairs.length, ∀ t (ht : t < B),
          let p := pairs.getD a ([], 0)
          (levelFrom gs lv0).getD (inW.getD (a * B + t) 0) 0 ≤ L ∧
          (suppFrom gs s0).getD (inW.getD (a * B + t) 0) ∅ =
            {oddWire (p.1.getD t ⟨0, by omega⟩)} ∪
            evenSet (p.1.drop (t + 1)).toFinset ∪ s0.getD p.2 ∅) := by
  intro pairs; induction pairs with
  | nil =>
    intro m0 s0 lv0 _ _ _ hAll _ _ _
    exact ⟨[], [], by simp, or2Good_nil m0, by simp, fun _ h => by simp at h, hAll, fun _ h => by simp at h⟩
  | cons p rest ih =>
    intro m0 s0 lv0 h2n hs0 hlv0 hAll hs_init hlv_init hpairs
    have hp := hpairs p List.mem_cons_self
    have hbw := buildBlockWires_props (n := n) H p.2 p.1 m0 (by omega) h2n hp.2.1
    obtain ⟨gs1, hgs1_eq⟩ := opaque_eq (buildBlockWires p.2 p.1 m0).1
    obtain ⟨ws1, hws1_eq⟩ := opaque_eq (buildBlockWires p.2 p.1 m0).2.1
    have hg1 : gs1.length ≤ 3 * B := by rw [hgs1_eq, ← hp.1]; exact hbw.1
    have hgood1 : OR2Good m0 gs1 := by rw [hgs1_eq]; exact hbw.2.1
    have hwl1 : ws1.length = B := by rw [hws1_eq, ← hp.1]; exact hbw.2.2.1
    have hwlt1 : ∀ w ∈ ws1, w < m0 + gs1.length := by rw [hws1_eq, hgs1_eq]; exact hbw.2.2.2.1
    have hmax_bd : max (p.1.length - 1) (lv0.getD p.2 0) + 1 ≤ L := by omega
    have hsem1 := hbw.2.2.2.2.2 s0 lv0 hs0 hlv0 hAll hs_init hlv_init (le_trans hmax_bd hLH)
    rw [← hgs1_eq, ← hws1_eq] at hsem1
    obtain ⟨m1, hm1_eq⟩ := opaque_eq (m0 + gs1.length)
    obtain ⟨s1, hs1_eq⟩ := opaque_eq (suppFrom gs1 s0)
    obtain ⟨lv1, hlv1_eq⟩ := opaque_eq (levelFrom gs1 lv0)
    have hs1_len : s1.length = m1 := by rw [hs1_eq, length_suppFrom, hs0, hm1_eq]
    have hlv1_len : lv1.length = m1 := by rw [hlv1_eq, length_levelFrom, hlv0, hm1_eq]
    have hrest_ok : ∀ q ∈ rest, q.1.length = B ∧ q.2 < m1 ∧ lv1.getD q.2 0 ≤ L - 1 := by
      intro q hq
      have hqp := hpairs q (List.mem_cons_of_mem p hq)
      refine ⟨hqp.1, lt_of_lt_of_le hqp.2.1 (by rw [hm1_eq]; exact Nat.le_add_right _ _), ?_⟩
      rw [hlv1_eq, getD_levelFrom_lt gs1 lv0 q.2 (by rw [hlv0]; exact hqp.2.1)]; exact hqp.2.2
    obtain ⟨gs2, ws2, hg2, hgood2, hwl2, hwlt2, hAll2, hsem2⟩ :=
      ih m1 s1 lv1 (by rw [hm1_eq]; omega) hs1_len hlv1_len (by rw [hlv1_eq]; exact hsem1.1)
        (fun u hu => by rw [hs1_eq, getD_suppFrom_lt gs1 s0 u (by omega)]; exact hs_init u hu)
        (fun u hu => by rw [hlv1_eq, getD_levelFrom_lt gs1 lv0 u (by omega)]; exact hlv_init u hu)
        hrest_ok
    have hm1_le : m1 ≤ m0 + (gs1 ++ gs2).length := by rw [hm1_eq, List.length_append]; omega
    refine ⟨gs1 ++ gs2, ws1 ++ ws2,
      by rw [List.length_append, List.length_cons]; nlinarith,
      or2Good_append hgood1 (by rw [← hm1_eq]; exact hgood2),
      by rw [List.length_append, hwl1, hwl2, List.length_cons]; ring,
      ?_, by rw [levelFrom_append, ← hlv1_eq]; exact hAll2, fun a ha t ht => ?_⟩
    · intro w hw
      rcases List.mem_append.mp hw with h1 | h2
      · exact lt_of_lt_of_le (by rw [hm1_eq]; exact hwlt1 w h1) hm1_le
      · rw [List.length_append, ← Nat.add_assoc, ← hm1_eq]; exact hwlt2 w h2
    · cases a with
      | zero =>
        simp only [zero_mul, zero_add, List.getD_cons_zero]
        rw [getD_append_left ws1 ws2 t 0 (by omega)]
        have hwlt : ws1.getD t 0 < m1 := by
          rw [hm1_eq]; exact hwlt1 _ (getD_mem_of_lt ws1 t 0 (by omega))
        have ht1 : t < p.1.length := by omega
        constructor
        · rw [levelFrom_append, ← hlv1_eq, getD_levelFrom_lt gs2 lv1 _ (by rw [hlv1_len]; exact hwlt), hlv1_eq]
          exact le_trans (hsem1.2.2.2.1 t ht1) hmax_bd
        · rw [suppFrom_append, ← hs1_eq, getD_suppFrom_lt gs2 s1 _ (by rw [hs1_len]; exact hwlt), hs1_eq]
          rw [hsem1.2.2.2.2 t ht1, getD_eq_getElem_of_lt p.1 t _ ht1]
      | succ a' =>
        simp only [List.getD_cons_succ]
        have ha' : a' < rest.length := by simp at ha; omega
        have hidx : (a' + 1) * B + t = B + (a' * B + t) := by ring
        rw [hidx, getD_append_right ws1 ws2 _ 0 (by omega), hwl1, Nat.add_sub_cancel_left]
        have h2 := hsem2 a' ha' t ht
        have hq_mem : rest.getD a' ([], 0) ∈ rest := getD_mem_of_lt rest a' _ ha'
        have hq_lt := (hpairs _ (List.mem_cons_of_mem p hq_mem)).2.1
        rw [levelFrom_append, ← hlv1_eq, suppFrom_append, ← hs1_eq]
        refine ⟨h2.1, ?_⟩
        rw [h2.2, hs1_eq, getD_suppFrom_lt gs1 s0 _ (by rw [hs0]; exact hq_lt)]

-- Chunk tournament: small (L < 8) and large (L ≥ 8)

private lemma exists_chunkTournament_small {n : ℕ} (H L : ℕ) (hL_lt : L < 8) (hLH : L ≤ H)
    (X : List (Fin n)) (hXlen : X.length = 2 ^ L) (hXnd : X.Nodup)
    (m0 : ℕ) (s0 : List (Finset (Fin (2 * n)))) (lv0 : List ℕ)
    (h2n : 2 * n ≤ m0) (hs0 : s0.length = m0) (hlv0 : lv0.length = m0) (hAll : AllLvLe H lv0)
    (hs_init : ∀ (u : ℕ) (hu : u < 2 * n), s0.getD u ∅ = {⟨u, hu⟩})
    (hlv_init : ∀ u < 2 * n, lv0.getD u 0 = 0) :
    ∃ (gs : List Gate) (root : ℕ) (inW : List ℕ) (T : Fin X.length → Finset (Fin n)),
      gs.length ≤ 8 * 2 ^ L ∧ OR2Good m0 gs ∧
      root < m0 + gs.length ∧ inW.length = X.length ∧ (∀ w ∈ inW, w < m0 + gs.length) ∧
      AllLvLe H (levelFrom gs lv0) ∧
      (levelFrom gs lv0).getD root 0 ≤ L ∧
      (suppFrom gs s0).getD root ∅ = evenSet X.toFinset ∧
      (∀ a : Fin X.length, X[a] ∈ T a ∧ T a ⊆ X.toFinset) ∧
      (∀ a b : Fin X.length, a ≠ b → X[b] ∈ T a ∨ X[a] ∈ T b) ∧
      (∀ a : Fin X.length, (levelFrom gs lv0).getD (inW.getD a.val 0) 0 ≤ L) ∧
      (∀ a : Fin X.length, (suppFrom gs s0).getD (inW.getD a.val 0) ∅ = targetSet X[a] (T a)) := by
  have hpow_pos : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by omega)
  let xs : List ℕ := X.map (fun j => 2 * j.val)
  have hxs_len : xs.length = 2 ^ L := by simp [xs, hXlen]
  have hxs_lt : ∀ u ∈ xs, u < m0 := by
    intro u hu; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hu; have := j.isLt; omega
  have hbt := buildBinTree_props (n := n) H 0 L xs m0 (by omega) (by omega) (by omega) hxs_lt
  obtain ⟨rB, hrB_eq⟩ := opaque_eq (buildBinTree L xs m0)
  rw [← hrB_eq] at hbt
  obtain ⟨mB, hmB_eq⟩ := opaque_eq (m0 + rB.1.length)
  obtain ⟨sB, hsB_eq⟩ := opaque_eq (suppFrom rB.1 s0)
  obtain ⟨lvB, hlvB_eq⟩ := opaque_eq (levelFrom rB.1 lv0)
  have hB_sem := hbt.2.2.2.2.2 s0 lv0 hs0 hlv0 hAll (fun u hu => by
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hu
    have := hlv_init (2 * j.val) (by have := j.isLt; omega); omega)
  have hsB_len : sB.length = mB := by rw [hsB_eq, length_suppFrom, hs0, hmB_eq]
  have hlvB_len : lvB.length = mB := by rw [hlvB_eq, length_levelFrom, hlv0, hmB_eq]
  let tasks : List (ℕ × List ℕ) :=
    List.ofFn (fun a : Fin X.length => (2 * X[a].val + 1, rB.2.2.getD a.val []))
  have htasks_len : tasks.length = X.length := List.length_ofFn
  have htasks_ok : ∀ p ∈ tasks, p.1 < mB ∧ SibOk H 0 L lvB p.2 mB := by
    intro p hp
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hp
    have halt : a.val < xs.length := by rw [hxs_len, ← hXlen]; exact a.isLt
    have hi_s := hB_sem.2.2.2 a.val halt
    refine ⟨by have := X[a].isLt; rw [hmB_eq]; omega, ?_⟩
    rw [hlvB_eq, hmB_eq]; exact hi_s.1
  have hcl := buildChainList_props (n := n) H 0 L mB lvB tasks mB (le_refl mB) htasks_ok
  obtain ⟨rC, hrC_eq⟩ := opaque_eq (buildChainList tasks mB)
  rw [← hrC_eq] at hcl
  have hC_sem := hcl.2.2.2.2 sB lvB hsB_len hlvB_len (by rw [hlvB_eq]; exact hB_sem.1) (fun _ _ => rfl) (by
    intro p hp
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hp
    have hlt2n : 2 * X[a].val + 1 < 2 * n := by have := X[a].isLt; omega
    rw [hlvB_eq, getD_levelFrom_lt rB.1 lv0 _ (by omega), hlv_init _ hlt2n])
  have hC_len_le : rC.1.length ≤ 7 * 2 ^ L := by
    rw [hcl.1]
    have hsum_le : ∀ l : List (ℕ × List ℕ), (∀ p ∈ l, p.2.length ≤ L) →
        (l.map (fun p => p.2.length)).sum ≤ l.length * L := by
      intro l; induction l with
      | nil => intro _; simp
      | cons a tl ih =>
        intro hl; simp only [List.map_cons, List.sum_cons, List.length_cons]
        have h1 := hl a List.mem_cons_self
        have h2 := ih (fun x hx => hl x (List.mem_cons_of_mem a hx))
        nlinarith
    have h1 := hsum_le tasks (fun p hp => (htasks_ok p hp).2.1)
    rw [htasks_len, hXlen] at h1
    have h2 : 2 ^ L * L ≤ 2 ^ L * 7 := Nat.mul_le_mul_left _ (by omega)
    linarith
  have hmB_le : mB ≤ m0 + (rB.1 ++ rC.1).length := by rw [hmB_eq, List.length_append]; omega
  refine ⟨rB.1 ++ rC.1, rB.2.1, rC.2, fun _ => X.toFinset,
    by rw [List.length_append, hbt.1, hxs_len]; omega,
    or2Good_append hbt.2.1 (by rw [← hmB_eq]; exact hcl.2.1),
    lt_of_lt_of_le (by rw [hmB_eq]; exact hbt.2.2.1) hmB_le,
    by rw [hcl.2.2.1, htasks_len],
    fun w hw => by rw [List.length_append, ← Nat.add_assoc, ← hmB_eq]; exact hcl.2.2.2.1 w hw,
    by rw [levelFrom_append, ← hlvB_eq]; exact hC_sem.1,
    ?_, ?_,
    fun a => ⟨List.mem_toFinset.mpr (List.getElem_mem a.isLt), Finset.Subset.refl _⟩,
    fun a b _ => Or.inl (List.mem_toFinset.mpr (List.getElem_mem b.isLt)),
    fun a => ?_, fun a => ?_⟩
  · rw [levelFrom_append, ← hlvB_eq, getD_levelFrom_lt rC.1 lvB _ (by rw [hlvB_len, hmB_eq]; exact hbt.2.2.1), hlvB_eq]
    have := hB_sem.2.1; omega
  · rw [suppFrom_append, ← hsB_eq, getD_suppFrom_lt rC.1 sB _ (by rw [hsB_len, hmB_eq]; exact hbt.2.2.1),
        hsB_eq, hB_sem.2.2.1]
    exact unionSupp_map_even s0 hs_init X
  · rw [levelFrom_append, ← hlvB_eq]
    have := (hC_sem.2 a.val (by rw [htasks_len]; exact a.isLt)).1; omega
  · rw [suppFrom_append, ← hsB_eq]
    have h2 := (hC_sem.2 a.val (by rw [htasks_len]; exact a.isLt)).2
    rw [h2]
    have hta : tasks.getD a.val (0, []) = (2 * X[a].val + 1, rB.2.2.getD a.val []) := by
      dsimp only [tasks]; exact getD_ofFn _ a.val _ a.isLt
    rw [hta]
    have hodd_s : sB.getD (2 * X[a].val + 1) ∅ = {oddWire X[a]} := by
      rw [hsB_eq, getD_suppFrom_lt rB.1 s0 _ (by have := X[a].isLt; omega),
          hs_init _ (by have := X[a].isLt; omega)]; rfl
    have hsib_s : unionSupp sB (rB.2.2.getD a.val []) = evenSet (X.toFinset.erase X[a]) := by
      rw [hsB_eq, (hB_sem.2.2.2 a.val (by rw [hxs_len, ← hXlen]; exact a.isLt)).2]
      exact unionSupp_eraseIdx_nodup s0 hs_init X hXnd a.val a.isLt
    rw [hodd_s, hsib_s]
    exact oddWire_union_evenSet_eq_targetSet X[a] X.toFinset (List.mem_toFinset.mpr (List.getElem_mem a.isLt))

private lemma chunkLarge_tourn_and_supp {n M half B : ℕ} (hM_eq : M = 2 * half) (hhalf_pos : 1 ≤ half)
    (hB_pos : 1 ≤ B) (hn_pos : 0 < n) (X : List (Fin n)) (hXlen : X.length = M * B) (hXnd : X.Nodup) :
    let blk : ℕ → List (Fin n) := fun a => (X.drop (a * B)).take B
    let T : Fin X.length → Finset (Fin n) := fun idx =>
      let a := idx.val / B
      let t := idx.val % B
      ((blk a).drop t).toFinset ∪ (fwdBlockSet M half a).biUnion (fun b => (blk b).toFinset)
    (∀ idx : Fin X.length, X[idx] ∈ T idx ∧ T idx ⊆ X.toFinset) ∧
    (∀ idx1 idx2 : Fin X.length, idx1 ≠ idx2 → X[idx2] ∈ T idx1 ∨ X[idx1] ∈ T idx2) ∧
    (∀ idx : Fin X.length,
      let a := idx.val / B
      let t := idx.val % B
      ({oddWire ((blk a).getD t ⟨0, hn_pos⟩)} : Finset (Fin (2 * n))) ∪
        evenSet ((blk a).drop (t + 1)).toFinset ∪
        (fwdBlockSet M half a).biUnion (fun b => evenSet (blk b).toFinset) =
      targetSet X[idx] (T idx)) := by
  have hM_pos : 1 ≤ M := by omega
  let blk : ℕ → List (Fin n) := fun a => (X.drop (a * B)).take B
  let T : Fin X.length → Finset (Fin n) := fun idx =>
    let a := idx.val / B
    let t := idx.val % B
    ((blk a).drop t).toFinset ∪ (fwdBlockSet M half a).biUnion (fun b => (blk b).toFinset)
  have hmul_lt : ∀ a < M, a * B + B ≤ M * B := fun a ha => by
    have h1 : (a + 1) * B ≤ M * B := Nat.mul_le_mul_right B (by omega)
    have h2 : (a + 1) * B = a * B + B := by ring
    omega
  have hblk_len : ∀ a < M, (blk a).length = B := fun a ha => by
    dsimp only [blk]; rw [List.length_take, List.length_drop, hXlen]
    have := hmul_lt a ha; omega
  have hblk_sub : ∀ a < M, (blk a).toFinset ⊆ X.toFinset := fun a _ x hx => by
    rw [List.mem_toFinset] at hx ⊢
    exact List.mem_of_mem_drop (List.mem_of_mem_take hx)
  have hblk_get : ∀ (a : ℕ) (ha : a < M) (t : ℕ) (ht : t < B),
      (blk a).getD t ⟨0, hn_pos⟩ = X[a * B + t]'(by rw [hXlen]; have := hmul_lt a ha; omega) := by
    intro a ha t ht
    rw [getD_eq_getElem_of_lt (blk a) t _ (by rw [hblk_len a ha]; exact ht)]
    dsimp only [blk]; rw [List.getElem_take, List.getElem_drop]
  have hblk_disj : ∀ a b : ℕ, a < M → b < M → a ≠ b → Disjoint (blk a).toFinset (blk b).toFinset := by
    intro a b ha hb hne
    rw [Finset.disjoint_left]
    intro x hxa hxb
    obtain ⟨t1, ht1, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hxa)
    obtain ⟨t2, ht2, heq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hxb)
    have ht1B : t1 < B := by rw [hblk_len a ha] at ht1; exact ht1
    have ht2B : t2 < B := by rw [hblk_len b hb] at ht2; exact ht2
    have hlt1 : a * B + t1 < X.length := by rw [hXlen]; have := hmul_lt a ha; omega
    have hlt2 : b * B + t2 < X.length := by rw [hXlen]; have := hmul_lt b hb; omega
    have h1 : (blk a)[t1] = X[a * B + t1]'hlt1 := by dsimp only [blk]; rw [List.getElem_take, List.getElem_drop]
    have h2 : (blk b)[t2] = X[b * B + t2]'hlt2 := by dsimp only [blk]; rw [List.getElem_take, List.getElem_drop]
    rw [h1, h2] at heq
    have hinj := (List.nodup_iff_injective_getElem.mp hXnd) (a₁ := ⟨b * B + t2, hlt2⟩) (a₂ := ⟨a * B + t1, hlt1⟩) heq
    have hveq : b * B + t2 = a * B + t1 := congrArg Fin.val hinj
    have hdiv : (b * B + t2) / B = (a * B + t1) / B := congrArg (· / B) hveq
    rw [mul_comm b B, mul_comm a B, Nat.mul_add_div hB_pos, Nat.mul_add_div hB_pos,
        Nat.div_eq_of_lt ht2B, Nat.div_eq_of_lt ht1B] at hdiv
    exact hne (by omega)
  have hmod_ge : ∀ idx : Fin X.length, idx.val / B < M ∧ idx.val % B < B ∧
      (idx.val / B) * B + idx.val % B = idx.val := fun idx => by
    have hlt : idx.val < M * B := by rw [← hXlen]; exact idx.isLt
    exact ⟨Nat.div_lt_of_lt_mul (by rwa [mul_comm]), Nat.mod_lt _ hB_pos,
      by rw [mul_comm]; exact Nat.div_add_mod idx.val B⟩
  have hmem_drop : ∀ (a : ℕ) (ha : a < M) (t u : ℕ) (htu : t ≤ u) (hu : u < B),
      X[a * B + u]'(by rw [hXlen]; have := hmul_lt a ha; omega) ∈ ((blk a).drop t).toFinset := by
    intro a ha t u htu hu
    rw [List.mem_toFinset, List.mem_iff_getElem]
    refine ⟨u - t, by rw [List.length_drop, hblk_len a ha]; omega, ?_⟩
    rw [List.getElem_drop]
    dsimp only [blk]; rw [List.getElem_take, List.getElem_drop]
    congr 1; omega
  have hT_in : ∀ idx : Fin X.length, X[idx] ∈ T idx ∧ T idx ⊆ X.toFinset := by
    intro idx
    obtain ⟨ha, ht, heq⟩ := hmod_ge idx
    refine ⟨Finset.mem_union_left _ ?_, Finset.union_subset ?_ ?_⟩
    · have := hmem_drop (idx.val / B) ha (idx.val % B) (idx.val % B) (le_refl _) ht
      simpa [heq] using this
    · intro x hx
      exact hblk_sub (idx.val / B) ha (List.mem_toFinset.mpr (List.mem_of_mem_drop (List.mem_toFinset.mp hx)))
    · intro x hx
      obtain ⟨b, hb, hxb⟩ := Finset.mem_biUnion.mp hx
      have hbM : b < M := by obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hb; exact Nat.mod_lt _ hM_pos
      exact hblk_sub b hbM hxb
  refine ⟨hT_in, ?_, ?_⟩
  · intro idx1 idx2 hne
    obtain ⟨ha1, ht1, heq1⟩ := hmod_ge idx1
    obtain ⟨ha2, ht2, heq2⟩ := hmod_ge idx2
    by_cases hab : idx1.val / B = idx2.val / B
    · have htn : idx1.val % B ≠ idx2.val % B := fun h => hne (Fin.ext (by rw [hab] at heq1; omega))
      by_cases hlt : idx1.val % B < idx2.val % B
      · left; refine Finset.mem_union_left _ ?_
        have := hmem_drop (idx1.val / B) ha1 (idx1.val % B) (idx2.val % B) (by omega) ht2
        simpa [hab, heq2] using this
      · right; refine Finset.mem_union_left _ ?_
        have := hmem_drop (idx2.val / B) ha2 (idx2.val % B) (idx1.val % B) (by omega) ht1
        simpa [← hab, heq1] using this
    · rcases (fwdBlockSet_props half hhalf_pos).2 (idx1.val / B) (idx2.val / B)
          (by rw [← hM_eq]; exact ha1) (by rw [← hM_eq]; exact ha2) hab with hf1 | hf2
      · left; refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨idx2.val / B, by rwa [← hM_eq] at hf1, ?_⟩)
        have := hmem_drop (idx2.val / B) ha2 0 (idx2.val % B) (Nat.zero_le _) ht2
        simpa [heq2] using this
      · right; refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨idx1.val / B, by rwa [← hM_eq] at hf2, ?_⟩)
        have := hmem_drop (idx1.val / B) ha1 0 (idx1.val % B) (Nat.zero_le _) ht1
        simpa [heq1] using this
  · intro idx
    obtain ⟨ha, ht, heq⟩ := hmod_ge idx
    let a := idx.val / B
    let t := idx.val % B
    change ({oddWire ((blk a).getD t ⟨0, hn_pos⟩)} : Finset (Fin (2 * n))) ∪
      evenSet ((blk a).drop (t + 1)).toFinset ∪
      (fwdBlockSet M half a).biUnion (fun b => evenSet (blk b).toFinset) = targetSet X[idx] (T idx)
    have hgetX : (blk a).getD t ⟨0, hn_pos⟩ = X[idx] := by
      rw [hblk_get a ha t ht]; congr 1
    rw [hgetX, Finset.union_assoc, ← oddWire_union_evenSet_eq_targetSet X[idx] (T idx) (hT_in idx).1]
    congr 1
    have hnot_drop : X[idx] ∉ ((blk a).drop (t + 1)).toFinset := by
      intro hm
      obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hm)
      rw [List.getElem_drop] at hkeq
      rw [List.length_drop, hblk_len a ha] at hk
      have hlt1 : a * B + (t + 1 + k) < X.length := by rw [hXlen]; have := hmul_lt a ha; omega
      have h1 : (blk a)[t + 1 + k]'(by rw [hblk_len a ha]; omega) = X[a * B + (t + 1 + k)]'hlt1 := by
        dsimp only [blk]; rw [List.getElem_take, List.getElem_drop]
      rw [h1] at hkeq
      have hinj := (List.nodup_iff_injective_getElem.mp hXnd) (a₁ := ⟨a * B + (t + 1 + k), hlt1⟩) (a₂ := idx) hkeq
      have hveq : a * B + (t + 1 + k) = idx.val := congrArg Fin.val hinj
      dsimp only [a, t] at hveq; omega
    have hnot_fwd : X[idx] ∉ (fwdBlockSet M half a).biUnion (fun b => (blk b).toFinset) := by
      intro hm
      obtain ⟨b, hb, hxb⟩ := Finset.mem_biUnion.mp hm
      have hbM : b < M := by obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hb; exact Nat.mod_lt _ hM_pos
      have hne : a ≠ b := fun h => by
        subst h; exact (fwdBlockSet_props half hhalf_pos).1 a (by rw [← hM_eq]; exact ha) (by rwa [← hM_eq])
      have hxa : X[idx] ∈ (blk a).toFinset := by
        rw [← hgetX]; exact List.mem_toFinset.mpr (getD_mem_of_lt _ _ _ (by rw [hblk_len a ha]; exact ht))
      exact Finset.disjoint_left.mp (hblk_disj a b ha hbM hne) hxa hxb
    have hdrop_eq : ((blk a).drop t).toFinset.erase X[idx] = ((blk a).drop (t + 1)).toFinset := by
      have hcons : (blk a).drop t = X[idx] :: (blk a).drop (t + 1) := by
        rw [List.drop_eq_getElem_cons (by rw [hblk_len a ha]; exact ht)]
        congr 1; rw [← getD_eq_getElem_of_lt (blk a) t ⟨0, hn_pos⟩ (by rw [hblk_len a ha]; exact ht), hgetX]
      rw [hcons, List.toFinset_cons, Finset.erase_insert hnot_drop]
    have hTerase : (T idx).erase X[idx] =
        ((blk a).drop (t + 1)).toFinset ∪ (fwdBlockSet M half a).biUnion (fun b => (blk b).toFinset) := by
      dsimp only [T]
      rw [Finset.erase_union_distrib, hdrop_eq, Finset.erase_eq_of_notMem hnot_fwd]
    rw [hTerase, evenSet_union]
    congr 1
    ext z
    simp only [Finset.mem_biUnion, evenSet, Finset.mem_image]
    constructor
    · rintro ⟨b, hb, x, hx, rfl⟩; exact ⟨x, ⟨b, hb, hx⟩, rfl⟩
    · rintro ⟨x, ⟨b, hb, hx⟩, rfl⟩; exact ⟨b, hb, x, hx, rfl⟩

private lemma exists_chunkTournament_large {n : ℕ} (H L : ℕ) (hL_ge : 8 ≤ L) (hLH : L ≤ H)
    (X : List (Fin n)) (hXlen : X.length = 2 ^ L) (hXnd : X.Nodup)
    (m0 : ℕ) (s0 : List (Finset (Fin (2 * n)))) (lv0 : List ℕ)
    (h2n : 2 * n ≤ m0) (hs0 : s0.length = m0) (hlv0 : lv0.length = m0) (hAll : AllLvLe H lv0)
    (hs_init : ∀ (u : ℕ) (hu : u < 2 * n), s0.getD u ∅ = {⟨u, hu⟩})
    (hlv_init : ∀ u < 2 * n, lv0.getD u 0 = 0) :
    ∃ (gs : List Gate) (root : ℕ) (inW : List ℕ) (T : Fin X.length → Finset (Fin n)),
      gs.length ≤ 8 * 2 ^ L ∧ OR2Good m0 gs ∧
      root < m0 + gs.length ∧ inW.length = X.length ∧ (∀ w ∈ inW, w < m0 + gs.length) ∧
      AllLvLe H (levelFrom gs lv0) ∧
      (levelFrom gs lv0).getD root 0 ≤ L ∧
      (suppFrom gs s0).getD root ∅ = evenSet X.toFinset ∧
      (∀ a : Fin X.length, X[a] ∈ T a ∧ T a ⊆ X.toFinset) ∧
      (∀ a b : Fin X.length, a ≠ b → X[b] ∈ T a ∨ X[a] ∈ T b) ∧
      (∀ a : Fin X.length, (levelFrom gs lv0).getD (inW.getD a.val 0) 0 ≤ L) ∧
      (∀ a : Fin X.length, (suppFrom gs s0).getD (inW.getD a.val 0) ∅ = targetSet X[a] (T a)) := by
  let r := Nat.log 2 (L - 3)
  let B := 2 ^ r
  have hB_le : B ≤ L - 3 := Nat.pow_log_le_self 2 (by omega)
  have h2B_gt : L - 3 < 2 * B := by
    have := Nat.lt_pow_succ_log_self (b := 2) (by omega) (L - 3)
    rw [pow_succ, mul_comm] at this; exact this
  have hr_ge : 2 ≤ r := by
    have h4 : 2 ^ 2 ≤ L - 3 := by omega
    exact (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr h4
  have hr_lt_B : r < B := Nat.lt_two_pow_self
  have hB_ge : 4 ≤ B := by
    have : 2 ^ 2 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr_ge
    simpa [B] using this
  let q := L - r
  have hq_ge : 3 ≤ q := by omega
  have hrq : r + q = L := by omega
  let M := 2 ^ q
  let half := 2 ^ (q - 1)
  have hMB : M * B = 2 ^ L := by dsimp only [M, B]; rw [← pow_add]; congr 1; omega
  have hM_eq : M = 2 * half := by
    dsimp only [M, half]
    have : q = (q - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ, mul_comm]
  have hM_pos : 1 ≤ M := Nat.one_le_pow q 2 (by omega)
  have hhalf_pos : 1 ≤ half := Nat.one_le_pow (q - 1) 2 (by omega)
  have hq_le_2B : q - 1 ≤ 2 * B := by omega
  -- Chop X into M micro-blocks of size B
  have hn_pos : 0 < n := by
    have h1 : 0 < X.length := by rw [hXlen]; exact Nat.pow_pos (by omega)
    exact Nat.pos_of_ne_zero (fun h0 => by have := (X[0]'h1).isLt; omega)
  let blk : ℕ → List (Fin n) := fun a => (X.drop (a * B)).take B
  let blks : List (List (Fin n)) := List.ofFn (fun a : Fin M => blk a.val)
  have hmul_lt : ∀ a < M, a * B + B ≤ M * B := fun a ha => by
    have h1 : (a + 1) * B ≤ M * B := Nat.mul_le_mul_right B (by omega)
    have h2 : (a + 1) * B = a * B + B := by ring
    omega
  have hblk_len : ∀ a < M, (blk a).length = B := fun a ha => by
    dsimp only [blk]; rw [List.length_take, List.length_drop, hXlen, ← hMB]
    have := hmul_lt a ha; omega
  have hblk_get : ∀ (a : ℕ) (ha : a < M) (t : ℕ) (ht : t < B),
      (blk a).getD t ⟨0, hn_pos⟩ = X[a * B + t]'(by rw [hXlen, ← hMB]; have := hmul_lt a ha; omega) := by
    intro a ha t ht
    rw [getD_eq_getElem_of_lt (blk a) t _ (by rw [hblk_len a ha]; exact ht)]
    dsimp only [blk]; rw [List.getElem_take, List.getElem_drop]
  have hblk_cover : (Finset.range M).biUnion (fun a => (blk a).toFinset) = X.toFinset := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_range, List.mem_toFinset]
    constructor
    · rintro ⟨a, ha, hx⟩; exact List.mem_of_mem_drop (List.mem_of_mem_take hx)
    · intro hx
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hx
      have hidxMB : idx < M * B := by rw [hMB, ← hXlen]; exact hidx
      have ha : idx / B < M := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      have ht : idx % B < B := Nat.mod_lt idx (by omega)
      refine ⟨idx / B, ha, ?_⟩
      have hge := hblk_get (idx / B) ha (idx % B) ht
      have heq_idx : idx / B * B + idx % B = idx := by
        rw [mul_comm]; exact Nat.div_add_mod idx B
      have hmem : (blk (idx / B)).getD (idx % B) ⟨0, hn_pos⟩ ∈ blk (idx / B) :=
        getD_mem_of_lt _ _ _ (by rw [hblk_len _ ha]; exact ht)
      rw [hge] at hmem
      have hx_eq : X[idx / B * B + idx % B]'(by rw [hXlen, ← hMB]; have := hmul_lt (idx / B) ha; omega) = X[idx] := by
        congr 1
      rwa [← hx_eq]
  -- Stage 1: Micro-block totals T_a
  obtain ⟨gs1, roots, hg1, hgood1, hrlen, hrlt, hAll1, hrlv, hrs⟩ :=
    exists_microBlockRoots (n := n) H r B rfl (by omega) blks m0 s0 lv0 h2n hs0 hlv0 hAll hs_init hlv_init
      (fun b hb => by obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hb; exact hblk_len a.val a.isLt)
  obtain ⟨m1, hm1_eq⟩ := opaque_eq (m0 + gs1.length)
  obtain ⟨s1, hs1_eq⟩ := opaque_eq (suppFrom gs1 s0)
  obtain ⟨lv1, hlv1_eq⟩ := opaque_eq (levelFrom gs1 lv0)
  have hs1_len : s1.length = m1 := by rw [hs1_eq, length_suppFrom, hs0, hm1_eq]
  have hlv1_len : lv1.length = m1 := by rw [hlv1_eq, length_levelFrom, hlv0, hm1_eq]
  have hblks_len : blks.length = M := List.length_ofFn
  -- Stage 2: Chunk root via buildBinTree q roots
  have hbt := buildBinTree_props (n := n) H r q roots m1 (by omega) (by rw [hrlen, hblks_len]; exact hM_pos)
    (by rw [hrlen, hblks_len]) (fun w hw => by rw [hm1_eq]; exact hrlt w hw)
  obtain ⟨gs2, hgs2_eq⟩ := opaque_eq (buildBinTree q roots m1).1
  obtain ⟨root, hroot_eq⟩ := opaque_eq (buildBinTree q roots m1).2.1
  have hg2 : gs2.length = M - 1 := by rw [hgs2_eq, hbt.1, hrlen, hblks_len]
  have hgood2 : OR2Good m1 gs2 := by rw [hgs2_eq]; exact hbt.2.1
  have hroot_lt2 : root < m1 + gs2.length := by rw [hroot_eq, hgs2_eq]; exact hbt.2.2.1
  have hsem2 := hbt.2.2.2.2.2 s1 lv1 hs1_len hlv1_len (by rw [hlv1_eq]; exact hAll1) (fun w hw => by
    obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp hw
    have haM : a < blks.length := by rw [← hrlen]; exact ha
    have := hrlv a haM
    rw [getD_eq_getElem_of_lt roots a 0 ha] at this
    rw [hlv1_eq]; exact this)
  rw [← hgs2_eq, ← hroot_eq] at hsem2
  obtain ⟨m2, hm2_eq⟩ := opaque_eq (m1 + gs2.length)
  obtain ⟨s2, hs2_eq⟩ := opaque_eq (suppFrom gs2 s1)
  obtain ⟨lv2, hlv2_eq⟩ := opaque_eq (levelFrom gs2 lv1)
  have hs2_len : s2.length = m2 := by rw [hs2_eq, length_suppFrom, hs1_len, hm2_eq]
  have hlv2_len : lv2.length = m2 := by rw [hlv2_eq, length_levelFrom, hlv1_len, hm2_eq]
  have hroot_supp : s2.getD root ∅ = evenSet X.toFinset := by
    rw [hs2_eq, hsem2.2.2.1]
    have hus : ∀ k ≤ M, unionSupp s1 (roots.take k) =
        (Finset.range k).biUnion (fun a => evenSet (blk a).toFinset) := by
      intro k; induction k with
      | zero => intro _; simp [unionSupp_nil]
      | succ k ihk =>
        intro hk
        have hklt : k < roots.length := by rw [hrlen, hblks_len]; omega
        rw [List.take_succ_eq_append_getElem hklt, unionSupp_append, ihk (by omega),
            unionSupp_cons, unionSupp_nil, Finset.union_empty, Finset.range_add_one, Finset.biUnion_insert]
        have hrk : s1.getD roots[k] ∅ = evenSet (blk k).toFinset := by
          have := hrs k (by rw [hblks_len]; omega)
          rw [getD_eq_getElem_of_lt roots k 0 hklt] at this
          have hbk : blks.getD k [] = blk k := by dsimp only [blks]; exact getD_ofFn _ k [] (by omega)
          rw [hs1_eq, this, hbk]
        rw [hrk, Finset.union_comm]
    have hMtake := hus M (le_refl M)
    rw [List.take_of_length_le (by rw [hrlen, hblks_len])] at hMtake
    rw [hMtake, ← hblk_cover]
    ext z
    simp only [Finset.mem_biUnion, Finset.mem_range, evenSet, Finset.mem_image]
    constructor
    · rintro ⟨a, ha, x, hx, rfl⟩; exact ⟨x, ⟨a, ha, hx⟩, rfl⟩
    · rintro ⟨x, ⟨a, ha, hx⟩, rfl⟩; exact ⟨a, ha, x, hx, rfl⟩
  -- Stage 3: Cyclic sparse table on roots (q - 1 rounds)
  let Bsupp : ℕ → Finset (Fin (2 * n)) := fun a => evenSet (blk a).toFinset
  have hr_lt2 : ∀ w ∈ roots, w < m2 := fun w hw =>
    lt_of_lt_of_le (b := m1) (by rw [hm1_eq]; exact hrlt w hw) (by rw [hm2_eq]; exact Nat.le_add_right _ _)
  obtain ⟨gs3, tbl, hg3, hgood3, hAll3, htbl⟩ :=
    exists_cyclicSparseTable (n := n) H M r hM_pos Bsupp (q - 1) m2 roots s2 lv2
      (by omega) (by rw [hrlen, hblks_len]) hr_lt2 hs2_len hlv2_len (by rw [hlv2_eq]; exact hsem2.1)
      (fun a ha => by
        have hwlt : roots.getD a 0 < m1 := by rw [hm1_eq]; exact hrlt _ (getD_mem_of_lt roots a 0 (by rw [hrlen, hblks_len]; exact ha))
        rw [hlv2_eq, getD_levelFrom_lt gs2 lv1 _ (by rw [hlv1_len]; exact hwlt), hlv1_eq]
        exact hrlv a (by rw [hblks_len]; exact ha))
      (fun a ha => by
        have hwlt : roots.getD a 0 < m1 := by rw [hm1_eq]; exact hrlt _ (getD_mem_of_lt roots a 0 (by rw [hrlen, hblks_len]; exact ha))
        rw [hs2_eq, getD_suppFrom_lt gs2 s1 _ (by rw [hs1_len]; exact hwlt), hs1_eq]
        have hbk : blks.getD a [] = blk a := by dsimp only [blks]; exact getD_ofFn _ a [] ha
        rw [hrs a (by rw [hblks_len]; exact ha), hbk])
  obtain ⟨m3, hm3_eq⟩ := opaque_eq (m2 + gs3.length)
  obtain ⟨s3, hs3_eq⟩ := opaque_eq (suppFrom gs3 s2)
  obtain ⟨lv3, hlv3_eq⟩ := opaque_eq (levelFrom gs3 lv2)
  have hs3_len : s3.length = m3 := by rw [hs3_eq, length_suppFrom, hs2_len, hm3_eq]
  have hlv3_len : lv3.length = m3 := by rw [hlv3_eq, length_levelFrom, hlv2_len, hm3_eq]
  -- Stage 4: Forward-block wires fwdW
  obtain ⟨gs4, fwdW, hg4, hgood4, hfwd_len, hfwd_lt, hAll4, hfwd_lv, hfwd_s⟩ :=
    exists_allFwdWires (n := n) H r q hq_ge (by omega) Bsupp tbl m3 s3 lv3 hs3_len hlv3_len
      (by rw [hlv3_eq]; exact hAll3) (fun k hk => by
        have hk_p := htbl k hk
        exact ⟨hk_p.1, fun w hw => by rw [hm3_eq]; exact hk_p.2.1 w hw,
          fun x hx => by rw [hlv3_eq]; exact hk_p.2.2.1 x hx,
          fun x hx => by rw [hs3_eq]; exact hk_p.2.2.2 x hx⟩)
  obtain ⟨m4, hm4_eq⟩ := opaque_eq (m3 + gs4.length)
  obtain ⟨s4, hs4_eq⟩ := opaque_eq (suppFrom gs4 s3)
  obtain ⟨lv4, hlv4_eq⟩ := opaque_eq (levelFrom gs4 lv3)
  have hs4_len : s4.length = m4 := by rw [hs4_eq, length_suppFrom, hs3_len, hm4_eq]
  have hlv4_len : lv4.length = m4 := by rw [hlv4_eq, length_levelFrom, hlv3_len, hm4_eq]
  -- Stage 5: Micro-block inWires via exists_allBlockWires
  have hm0_le4 : m0 ≤ m4 := by rw [hm4_eq, hm3_eq, hm2_eq, hm1_eq]; omega
  have hs4_init : ∀ (u : ℕ) (hu : u < 2 * n), s4.getD u ∅ = {⟨u, hu⟩} := fun u hu => by
    rw [hs4_eq, getD_suppFrom_lt gs4 s3 u (by rw [hs3_len, hm3_eq, hm2_eq, hm1_eq]; omega),
        hs3_eq, getD_suppFrom_lt gs3 s2 u (by rw [hs2_len, hm2_eq, hm1_eq]; omega),
        hs2_eq, getD_suppFrom_lt gs2 s1 u (by rw [hs1_len, hm1_eq]; omega),
        hs1_eq, getD_suppFrom_lt gs1 s0 u (by rw [hs0]; omega)]
    exact hs_init u hu
  have hlv4_init : ∀ u < 2 * n, lv4.getD u 0 = 0 := fun u hu => by
    rw [hlv4_eq, getD_levelFrom_lt gs4 lv3 u (by rw [hlv3_len, hm3_eq, hm2_eq, hm1_eq]; omega),
        hlv3_eq, getD_levelFrom_lt gs3 lv2 u (by rw [hlv2_len, hm2_eq, hm1_eq]; omega),
        hlv2_eq, getD_levelFrom_lt gs2 lv1 u (by rw [hlv1_len, hm1_eq]; omega),
        hlv1_eq, getD_levelFrom_lt gs1 lv0 u (by rw [hlv0]; omega)]
    exact hlv_init u hu
  let pairs : List (List (Fin n) × ℕ) := List.ofFn (fun a : Fin M => (blk a.val, fwdW.getD a.val 0))
  have hpairs_len : pairs.length = M := List.length_ofFn
  obtain ⟨gs5, inW, hg5, hgood5, hinW_len, hinW_lt, hAll5, hinW_sem⟩ :=
    exists_allBlockWires (n := n) hn_pos H B L (by omega) hB_le hLH pairs m4 s4 lv4
      (le_trans h2n hm0_le4) hs4_len hlv4_len (by rw [hlv4_eq]; exact hAll4) hs4_init hlv4_init
      (fun p hp => by
        obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hp
        refine ⟨hblk_len a.val a.isLt,
          by rw [hm4_eq]; exact hfwd_lt _ (getD_mem_of_lt fwdW a.val 0 (by rw [hfwd_len]; exact a.isLt)),
          ?_⟩
        dsimp only
        have hfl := hfwd_lv a.val a.isLt
        rw [hlv4_eq]
        have hrq' : r + q = L := hrq
        omega)
  -- Combine all 5 gate lists
  let gsAll := (((gs1 ++ gs2) ++ gs3) ++ gs4) ++ gs5
  have hgsAll_len : gsAll.length = gs1.length + gs2.length + gs3.length + gs4.length + gs5.length := by
    simp only [gsAll, List.length_append]
  have hgsAll_le : gsAll.length ≤ 8 * 2 ^ L := by
    rw [hgsAll_len, hg1, hblks_len, hg2, hg3, hg4, ← hMB]
    rw [hpairs_len] at hg5
    have h1 : M * (B - 1) + (M - 1) ≤ M * B := by
      have : M * (B - 1) + M = M * B := by rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
      omega
    have h2 : (q - 1) * M ≤ 2 * (M * B) := by
      calc (q - 1) * M ≤ (2 * B) * M := Nat.mul_le_mul_right M hq_le_2B
        _ = 2 * (M * B) := by ring
    have h3 : 2 ^ (q - 1) * (q - 2) ≤ M * B := by
      calc 2 ^ (q - 1) * (q - 2) ≤ half * (2 * B) := Nat.mul_le_mul_left half (by omega)
        _ = (2 * half) * B := by ring
        _ = M * B := by rw [← hM_eq]
    omega
  have hgoodAll : OR2Good m0 gsAll := by
    have g12 : OR2Good m0 (gs1 ++ gs2) := or2Good_append hgood1 (by rw [← hm1_eq]; exact hgood2)
    have g123 : OR2Good m0 ((gs1 ++ gs2) ++ gs3) :=
      or2Good_append g12 (by rw [List.length_append, ← Nat.add_assoc, ← hm1_eq, ← hm2_eq]; exact hgood3)
    have g1234 : OR2Good m0 (((gs1 ++ gs2) ++ gs3) ++ gs4) :=
      or2Good_append g123 (by simp only [List.length_append]; rw [← Nat.add_assoc, ← Nat.add_assoc, ← hm1_eq, ← hm2_eq, ← hm3_eq]; exact hgood4)
    exact or2Good_append g1234 (by simp only [List.length_append]; rw [← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc, ← hm1_eq, ← hm2_eq, ← hm3_eq, ← hm4_eq]; exact hgood5)
  have hlv_all : levelFrom gsAll lv0 = levelFrom gs5 lv4 := by
    simp only [gsAll, levelFrom_append, ← hlv1_eq, ← hlv2_eq, ← hlv3_eq, ← hlv4_eq]
  have hs_all : suppFrom gsAll s0 = suppFrom gs5 s4 := by
    simp only [gsAll, suppFrom_append, ← hs1_eq, ← hs2_eq, ← hs3_eq, ← hs4_eq]
  have hm2_le_all : m2 ≤ m0 + gsAll.length := by rw [hgsAll_len, hm2_eq, hm1_eq]; omega
  -- Use chunkLarge_tourn_and_supp
  have hcts := chunkLarge_tourn_and_supp (B := B) hM_eq hhalf_pos (by omega) hn_pos X (by rw [hXlen, hMB]) hXnd
  let T : Fin X.length → Finset (Fin n) := fun idx =>
    let a := idx.val / B
    let t := idx.val % B
    ((blk a).drop t).toFinset ∪ (fwdBlockSet M half a).biUnion (fun b => (blk b).toFinset)
  refine ⟨gsAll, root, inW, T, hgsAll_le, hgoodAll,
    lt_of_lt_of_le (b := m2) (by rw [hm2_eq]; exact hroot_lt2) hm2_le_all,
    by rw [hinW_len, hpairs_len, hMB, hXlen],
    fun w hw => by have h1 := hinW_lt w hw; rw [hgsAll_len]; rw [hm4_eq, hm3_eq, hm2_eq, hm1_eq] at h1; omega,
    by rw [hlv_all]; exact hAll5,
    ?_, ?_, hcts.1, hcts.2.1, fun idx => ?_, fun idx => ?_⟩
  · rw [hlv_all, getD_levelFrom_lt gs5 lv4 root (by rw [hlv4_len, hm4_eq, hm3_eq, hm2_eq]; omega),
        hlv4_eq, getD_levelFrom_lt gs4 lv3 root (by rw [hlv3_len, hm3_eq, hm2_eq]; omega),
        hlv3_eq, getD_levelFrom_lt gs3 lv2 root (by rw [hlv2_len, hm2_eq]; exact hroot_lt2),
        hlv2_eq]; have := hsem2.2.1; omega
  · rw [hs_all, getD_suppFrom_lt gs5 s4 root (by rw [hs4_len, hm4_eq, hm3_eq, hm2_eq]; omega),
        hs4_eq, getD_suppFrom_lt gs4 s3 root (by rw [hs3_len, hm3_eq, hm2_eq]; omega),
        hs3_eq, getD_suppFrom_lt gs3 s2 root (by rw [hs2_len, hm2_eq]; exact hroot_lt2)]
    exact hroot_supp
  · have hlt : idx.val < M * B := by rw [hMB, ← hXlen]; exact idx.isLt
    have ha : idx.val / B < M := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have ht : idx.val % B < B := Nat.mod_lt _ (by omega)
    have heq : (idx.val / B) * B + idx.val % B = idx.val := by rw [mul_comm]; exact Nat.div_add_mod idx.val B
    rw [hlv_all, ← heq]
    exact (hinW_sem (idx.val / B) (by rw [hpairs_len]; exact ha) (idx.val % B) ht).1
  · have hlt : idx.val < M * B := by rw [hMB, ← hXlen]; exact idx.isLt
    have ha : idx.val / B < M := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have ht : idx.val % B < B := Nat.mod_lt _ (by omega)
    have heq : (idx.val / B) * B + idx.val % B = idx.val := by rw [mul_comm]; exact Nat.div_add_mod idx.val B
    rw [hs_all]
    conv_lhs => rw [← heq]
    rw [(hinW_sem (idx.val / B) (by rw [hpairs_len]; exact ha) (idx.val % B) ht).2]
    have hpa : pairs.getD (idx.val / B) ([], 0) = (blk (idx.val / B), fwdW.getD (idx.val / B) 0) := by
      dsimp only [pairs]; exact getD_ofFn _ (idx.val / B) _ ha
    rw [hpa, hs4_eq, hfwd_s (idx.val / B) ha]
    exact hcts.2.2 idx

private lemma exists_chunkTournament {n : ℕ} (H L : ℕ) (hLH : L ≤ H)
    (X : List (Fin n)) (hXlen : X.length = 2 ^ L) (hXnd : X.Nodup)
    (m0 : ℕ) (s0 : List (Finset (Fin (2 * n)))) (lv0 : List ℕ)
    (h2n : 2 * n ≤ m0) (hs0 : s0.length = m0) (hlv0 : lv0.length = m0) (hAll : AllLvLe H lv0)
    (hs_init : ∀ (u : ℕ) (hu : u < 2 * n), s0.getD u ∅ = {⟨u, hu⟩})
    (hlv_init : ∀ u < 2 * n, lv0.getD u 0 = 0) :
    ∃ (gs : List Gate) (root : ℕ) (inW : List ℕ) (T : Fin X.length → Finset (Fin n)),
      gs.length ≤ 8 * 2 ^ L ∧ OR2Good m0 gs ∧
      root < m0 + gs.length ∧ inW.length = X.length ∧ (∀ w ∈ inW, w < m0 + gs.length) ∧
      AllLvLe H (levelFrom gs lv0) ∧
      (levelFrom gs lv0).getD root 0 ≤ L ∧
      (suppFrom gs s0).getD root ∅ = evenSet X.toFinset ∧
      (∀ a : Fin X.length, X[a] ∈ T a ∧ T a ⊆ X.toFinset) ∧
      (∀ a b : Fin X.length, a ≠ b → X[b] ∈ T a ∨ X[a] ∈ T b) ∧
      (∀ a : Fin X.length, (levelFrom gs lv0).getD (inW.getD a.val 0) 0 ≤ L) ∧
      (∀ a : Fin X.length, (suppFrom gs s0).getD (inW.getD a.val 0) ∅ = targetSet X[a] (T a)) := by
  by_cases hL : L < 8
  · exact exists_chunkTournament_small H L hL hLH X hXlen hXnd m0 s0 lv0 h2n hs0 hlv0 hAll hs_init hlv_init
  · exact exists_chunkTournament_large H L (by omega) hLH X hXlen hXnd m0 s0 lv0 h2n hs0 hlv0 hAll hs_init hlv_init

-- Run exists_chunkTournament across all chunks in a list

private lemma exists_allChunkTournaments {n : ℕ} (H : ℕ) :
    ∀ (chunks : List (ℕ × List (Fin n))) (m0 : ℕ)
      (s0 : List (Finset (Fin (2 * n)))) (lv0 : List ℕ),
      2 * n ≤ m0 → s0.length = m0 → lv0.length = m0 → AllLvLe H lv0 →
      (∀ (u : ℕ) (hu : u < 2 * n), s0.getD u ∅ = {⟨u, hu⟩}) →
      (∀ u < 2 * n, lv0.getD u 0 = 0) →
      (∀ p ∈ chunks, p.1 ≤ H ∧ p.2.length = 2 ^ p.1 ∧ p.2.Nodup) →
      ∃ (gs : List Gate) (roots : List ℕ) (inWs : List (List ℕ))
        (Ts : ∀ (cid : ℕ), cid < chunks.length → Fin (chunks.getD cid (0, [])).2.length → Finset (Fin n)),
        gs.length ≤ 8 * (chunks.map (fun p => 2 ^ p.1)).sum ∧ OR2Good m0 gs ∧
        roots.length = chunks.length ∧ (∀ w ∈ roots, w < m0 + gs.length) ∧
        inWs.length = chunks.length ∧
        AllLvLe H (levelFrom gs lv0) ∧
        (∀ cid (hcid : cid < chunks.length),
          let p := chunks.getD cid (0, [])
          let wList := inWs.getD cid []
          (levelFrom gs lv0).getD (roots.getD cid 0) 0 ≤ p.1 ∧
          (suppFrom gs s0).getD (roots.getD cid 0) ∅ = evenSet p.2.toFinset ∧
          wList.length = p.2.length ∧
          (∀ w ∈ wList, w < m0 + gs.length) ∧
          (∀ a : Fin p.2.length, p.2[a] ∈ Ts cid hcid a ∧ Ts cid hcid a ⊆ p.2.toFinset) ∧
          (∀ a b : Fin p.2.length, a ≠ b → p.2[b] ∈ Ts cid hcid a ∨ p.2[a] ∈ Ts cid hcid b) ∧
          (∀ a : Fin p.2.length, (levelFrom gs lv0).getD (wList.getD a.val 0) 0 ≤ p.1) ∧
          (∀ a : Fin p.2.length, (suppFrom gs s0).getD (wList.getD a.val 0) ∅ =
            targetSet p.2[a] (Ts cid hcid a))) := by
  intro chunks; induction chunks with
  | nil =>
    intro m0 s0 lv0 _ _ _ hAll _ _ _
    exact ⟨[], [], [], fun _ h => by simp at h, by simp, or2Good_nil m0, rfl,
      fun _ h => by simp at h, rfl, hAll, fun _ h => by simp at h⟩
  | cons p rest ih =>
    intro m0 s0 lv0 h2n hs0 hlv0 hAll hs_init hlv_init hch
    have hp := hch p List.mem_cons_self
    obtain ⟨gs1, rt1, inW1, T1, hg1, hgood1, hrt1_lt, hinW1_len, hinW1_lt,
            hAll1, hrt1_lv, hrt1_s, hT1_in, hT1_tourn, hinW1_lv, hinW1_s⟩ :=
      exists_chunkTournament H p.1 hp.1 p.2 hp.2.1 hp.2.2 m0 s0 lv0 h2n hs0 hlv0 hAll hs_init hlv_init
    obtain ⟨m1, hm1_eq⟩ := opaque_eq (m0 + gs1.length)
    obtain ⟨s1, hs1_eq⟩ := opaque_eq (suppFrom gs1 s0)
    obtain ⟨lv1, hlv1_eq⟩ := opaque_eq (levelFrom gs1 lv0)
    have hs1_len : s1.length = m1 := by rw [hs1_eq, length_suppFrom, hs0, hm1_eq]
    have hlv1_len : lv1.length = m1 := by rw [hlv1_eq, length_levelFrom, hlv0, hm1_eq]
    obtain ⟨gs2, rts2, inWs2, Ts2, hg2, hgood2, hr2_len, hr2_lt, hi2_len, hAll2, hsem2⟩ :=
      ih m1 s1 lv1 (by rw [hm1_eq]; omega) hs1_len hlv1_len (by rw [hlv1_eq]; exact hAll1)
        (fun u hu => by rw [hs1_eq, getD_suppFrom_lt gs1 s0 u (by omega)]; exact hs_init u hu)
        (fun u hu => by rw [hlv1_eq, getD_levelFrom_lt gs1 lv0 u (by omega)]; exact hlv_init u hu)
        (fun q hq => hch q (List.mem_cons_of_mem p hq))
    have hm1_le : m1 ≤ m0 + (gs1 ++ gs2).length := by rw [hm1_eq, List.length_append]; omega
    let Ts : ∀ (cid : ℕ), cid < (p :: rest).length → Fin ((p :: rest).getD cid (0, [])).2.length → Finset (Fin n) :=
      fun cid hcid => match cid with
        | 0 => T1
        | cid' + 1 => Ts2 cid' (by simp at hcid; omega)
    refine ⟨gs1 ++ gs2, rt1 :: rts2, inW1 :: inWs2, Ts,
      by rw [List.length_append, List.map_cons, List.sum_cons, mul_add]; omega,
      or2Good_append hgood1 (by rw [← hm1_eq]; exact hgood2),
      by simp [hr2_len], ?_, by simp [hi2_len],
      by rw [levelFrom_append, ← hlv1_eq]; exact hAll2,
      fun cid hcid => ?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact lt_of_lt_of_le (by rw [hm1_eq]; exact hrt1_lt) hm1_le
      · rw [List.length_append, ← Nat.add_assoc, ← hm1_eq]; exact hr2_lt w hw'
    · cases cid with
      | zero =>
        simp only [List.getD_cons_zero, Ts]
        refine ⟨?_, ?_, hinW1_len,
          fun w hw => lt_of_lt_of_le (by rw [hm1_eq]; exact hinW1_lt w hw) hm1_le,
          hT1_in, hT1_tourn, fun a => ?_, fun a => ?_⟩
        · rw [levelFrom_append, ← hlv1_eq, getD_levelFrom_lt gs2 lv1 rt1 (by rw [hlv1_len, hm1_eq]; exact hrt1_lt), hlv1_eq]
          exact hrt1_lv
        · rw [suppFrom_append, ← hs1_eq, getD_suppFrom_lt gs2 s1 rt1 (by rw [hs1_len, hm1_eq]; exact hrt1_lt), hs1_eq]
          exact hrt1_s
        · have hwlt : inW1.getD a.val 0 < m1 := by
            rw [hm1_eq]; exact hinW1_lt _ (getD_mem_of_lt inW1 a.val 0 (by rw [hinW1_len]; exact a.isLt))
          rw [levelFrom_append, ← hlv1_eq, getD_levelFrom_lt gs2 lv1 _ (by rw [hlv1_len]; exact hwlt), hlv1_eq]
          exact hinW1_lv a
        · have hwlt : inW1.getD a.val 0 < m1 := by
            rw [hm1_eq]; exact hinW1_lt _ (getD_mem_of_lt inW1 a.val 0 (by rw [hinW1_len]; exact a.isLt))
          rw [suppFrom_append, ← hs1_eq, getD_suppFrom_lt gs2 s1 _ (by rw [hs1_len]; exact hwlt), hs1_eq]
          exact hinW1_s a
      | succ cid' =>
        simp only [List.getD_cons_succ, Ts]
        have h2 := hsem2 cid' (by simp at hcid; omega)
        rw [levelFrom_append, ← hlv1_eq, suppFrom_append, ← hs1_eq]
        refine ⟨h2.1, h2.2.1, h2.2.2.1, fun w hw => ?_, h2.2.2.2.2.1, h2.2.2.2.2.2.1,
          h2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2⟩
        have := h2.2.2.2.1 w hw
        rw [List.length_append, ← Nat.add_assoc, ← hm1_eq]; exact this

-- =====================================================================
-- Section 4: Kraft Tree with Sibling Lists
-- =====================================================================

private def pairList : List (ℕ × List (ℕ × List ℕ)) → ℕ →
    List Gate × List (ℕ × List (ℕ × List ℕ))
  | [], _ => ([], [])
  | [a], _ => ([], [a])
  | (w1, l1) :: (w2, l2) :: rest, m =>
    let r := pairList rest (m + 1)
    (⟨GateOp.or, [w1, w2]⟩ :: r.1,
      (m, l1.map (fun p => (p.1, p.2 ++ [w2])) ++ l2.map (fun p => (p.1, p.2 ++ [w1]))) :: r.2)

private def flatCids (nodes : List (ℕ × List (ℕ × List ℕ))) : List ℕ :=
  nodes.flatMap (fun nd => nd.2.map Prod.fst)

private lemma flatCids_pairList :
    ∀ (nodes : List (ℕ × List (ℕ × List ℕ))) (m : ℕ),
      flatCids (pairList nodes m).2 = flatCids nodes
  | [], _ => rfl
  | [_], _ => rfl
  | (w1, l1) :: (w2, l2) :: rest, m => by
    have ih := flatCids_pairList rest (m + 1)
    dsimp only [pairList, flatCids]
    simp only [List.flatMap_cons, List.map_append, List.map_map]
    have h1 : l1.map (Prod.fst ∘ fun p : ℕ × List ℕ => (p.1, p.2 ++ [w2])) = l1.map Prod.fst := by
      induction l1 with
      | nil => rfl
      | cons _ _ ihl => simp [ihl]
    have h2 : l2.map (Prod.fst ∘ fun p : ℕ × List ℕ => (p.1, p.2 ++ [w1])) = l2.map Prod.fst := by
      induction l2 with
      | nil => rfl
      | cons _ _ ihl => simp [ihl]
    rw [h1, h2, List.append_assoc]
    congr 2

private lemma pairList_lengths :
    ∀ (nodes : List (ℕ × List (ℕ × List ℕ))) (m : ℕ),
      (pairList nodes m).1.length + (pairList nodes m).2.length = nodes.length ∧
      2 * (pairList nodes m).2.length ≤ nodes.length + 1
  | [], _ => by simp [pairList]
  | [_], _ => by simp [pairList]
  | _ :: _ :: rest, m => by
    have ih := pairList_lengths rest (m + 1)
    dsimp only [pairList]
    simp only [List.length_cons]
    omega

private def NodeOk {n : ℕ} (H r m : ℕ) (chunks : List (ℕ × List (Fin n)))
    (s : List (Finset (Fin (2 * n)))) (lv : List ℕ) (nd : ℕ × List (ℕ × List ℕ)) : Prop :=
  nd.1 < m ∧ lv.getD nd.1 0 ≤ r ∧
  s.getD nd.1 ∅ = (nd.2.map Prod.fst).toFinset.biUnion (fun cid => evenSet (chunks.getD cid (0, [])).2.toFinset) ∧
  ∀ p ∈ nd.2, p.1 < chunks.length ∧ (chunks.getD p.1 (0, [])).1 ≤ r ∧
    SibOk H (chunks.getD p.1 (0, [])).1 (r - (chunks.getD p.1 (0, [])).1) lv p.2 m ∧
    unionSupp s p.2 =
      ((nd.2.map Prod.fst).toFinset.erase p.1).biUnion (fun cid => evenSet (chunks.getD cid (0, [])).2.toFinset)

private lemma nodeOk_mono {n : ℕ} {H r r' m m' : ℕ} {chunks : List (ℕ × List (Fin n))}
    {s s' : List (Finset (Fin (2 * n)))} {lv lv' : List ℕ} {nd : ℕ × List (ℕ × List ℕ)}
    (hok : NodeOk H r m chunks s lv nd) (hr : r ≤ r') (hm : m ≤ m')
    (hs_ag : ∀ u < m, s'.getD u ∅ = s.getD u ∅)
    (hlv_ag : ∀ u < m, lv'.getD u 0 = lv.getD u 0) :
    NodeOk H r' m' chunks s' lv' nd := by
  refine ⟨lt_of_lt_of_le hok.1 hm, by rw [hlv_ag nd.1 hok.1]; have := hok.2.1; omega,
    by rw [hs_ag nd.1 hok.1]; exact hok.2.2.1, fun p hp => ?_⟩
  obtain ⟨hc1, hc2, hsib, hus⟩ := hok.2.2.2 p hp
  refine ⟨hc1, le_trans hc2 hr, sibOk_mono hsib (by omega) hm hlv_ag, ?_⟩
  rw [unionSupp_congr s' s p.2 (fun u hu => hs_ag u (hsib.2.1 u hu))]
  exact hus

private lemma pairList_props {n : ℕ} (H r : ℕ) (hrH : r < H)
    (chunks : List (ℕ × List (Fin n))) :
    ∀ (nodes : List (ℕ × List (ℕ × List ℕ))) (m : ℕ)
      (s : List (Finset (Fin (2 * n)))) (lv : List ℕ),
      s.length = m → lv.length = m → AllLvLe H lv →
      (flatCids nodes).Nodup →
      (∀ nd ∈ nodes, NodeOk H r m chunks s lv nd) →
      let res := pairList nodes m
      OR2Good m res.1 ∧ AllLvLe H (levelFrom res.1 lv) ∧
      ∀ nd ∈ res.2, NodeOk H (r + 1) (m + res.1.length) chunks (suppFrom res.1 s) (levelFrom res.1 lv) nd := by
  intro nodes
  match nodes with
  | [] =>
    intro m s lv _ _ hAll _ _
    dsimp only [pairList]
    exact ⟨or2Good_nil m, hAll, fun _ h => by simp at h⟩
  | [a] =>
    intro m s lv _ _ hAll _ hok
    dsimp only [pairList]
    refine ⟨or2Good_nil m, hAll, fun nd hnd => ?_⟩
    simp only [List.mem_singleton] at hnd; subst hnd
    simp only [List.length_nil, add_zero, suppFrom, levelFrom, List.foldl_nil]
    exact nodeOk_mono (hok nd List.mem_cons_self) (Nat.le_succ r) (le_refl m)
      (fun _ _ => rfl) (fun _ _ => rfl)
  | (w1, l1) :: (w2, l2) :: rest =>
    intro m s lv hs hlv hAll hnd hok
    have hok1 := hok (w1, l1) List.mem_cons_self
    have hok2 := hok (w2, l2) (List.mem_cons_of_mem _ List.mem_cons_self)
    dsimp only [NodeOk] at hok1 hok2
    have hokR : ∀ nd ∈ rest, NodeOk H r m chunks s lv nd := fun nd h =>
      hok nd (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
    have hflat_eq : flatCids ((w1, l1) :: (w2, l2) :: rest) =
        l1.map Prod.fst ++ l2.map Prod.fst ++ flatCids rest := by
      simp [flatCids, List.append_assoc]
    rw [hflat_eq, List.nodup_append, List.nodup_append] at hnd
    have hdisj12 : ∀ c, c ∈ l1.map Prod.fst → c ∉ l2.map Prod.fst :=
      fun c h1 h2 => hnd.1.2.2 c h1 c h2 rfl
    have hndR : (flatCids rest).Nodup := hnd.2.1
    let g0 : Gate := ⟨GateOp.or, [w1, w2]⟩
    obtain ⟨s1, hs1_eq⟩ := opaque_eq (suppFrom [g0] s)
    obtain ⟨lv1, hlv1_eq⟩ := opaque_eq (levelFrom [g0] lv)
    have hs1_len : s1.length = m + 1 := by rw [hs1_eq, length_suppFrom, hs]; simp
    have hlv1_len : lv1.length = m + 1 := by rw [hlv1_eq, length_levelFrom, hlv]; simp
    have hAll1 : AllLvLe H lv1 := by
      rw [hlv1_eq]; exact allLvLe_or2 hAll (by have := hok1.2.1; omega) (by have := hok2.2.1; omega)
    have hokR1 : ∀ nd ∈ rest, NodeOk H r (m + 1) chunks s1 lv1 nd := fun nd h =>
      nodeOk_mono (hokR nd h) (le_refl r) (Nat.le_succ m)
        (fun u hu => by rw [hs1_eq, getD_suppFrom_lt [g0] s u (by omega)])
        (fun u hu => by rw [hlv1_eq, getD_levelFrom_lt [g0] lv u (by omega)])
    have ih := pairList_props H r hrH chunks rest (m + 1) s1 lv1 hs1_len hlv1_len hAll1 hndR hokR1
    obtain ⟨gsR, hgsR_eq⟩ := opaque_eq (pairList rest (m + 1)).1
    obtain ⟨outR, houtR_eq⟩ := opaque_eq (pairList rest (m + 1)).2
    dsimp only at ih
    rw [← hgsR_eq, ← houtR_eq] at ih
    dsimp only [pairList]
    rw [← hgsR_eq, ← houtR_eq]
    have hsp : g0 :: gsR = [g0] ++ gsR := rfl
    have hgood : OR2Good m (g0 :: gsR) := by
      rw [hsp]; exact or2Good_append (or2Good_single hok1.1 hok2.1) (by simpa using ih.1)
    have hAll_end : AllLvLe H (levelFrom (g0 :: gsR) lv) := by
      rw [hsp, levelFrom_append, ← hlv1_eq]; exact ih.2.1
    refine ⟨hgood, hAll_end, fun nd hnd_mem => ?_⟩
    rcases List.mem_cons.mp hnd_mem with rfl | hmemR
    · -- New paired node
      have hm_lt : m < m + (g0 :: gsR).length := by simp
      have hlv_m : (levelFrom (g0 :: gsR) lv).getD m 0 ≤ r + 1 := by
        rw [hsp, levelFrom_append, ← hlv1_eq, getD_levelFrom_lt gsR lv1 m (by omega),
            hlv1_eq, ← hlv, getD_levelFrom_or2]
        have := hok1.2.1; have := hok2.2.1; omega
      have hmap_fst : ((l1.map (fun p => (p.1, p.2 ++ [w2])) ++
          l2.map (fun p => (p.1, p.2 ++ [w1]))).map Prod.fst) = l1.map Prod.fst ++ l2.map Prod.fst := by
        rw [List.map_append, List.map_map, List.map_map]
        congr 1 <;> (apply List.map_congr_left; intro _ _; rfl)
      have hs_m : (suppFrom (g0 :: gsR) s).getD m ∅ =
          ((l1.map (fun p => (p.1, p.2 ++ [w2])) ++
            l2.map (fun p => (p.1, p.2 ++ [w1]))).map Prod.fst).toFinset.biUnion
            (fun cid => evenSet (chunks.getD cid (0, [])).2.toFinset) := by
        rw [hsp, suppFrom_append, ← hs1_eq, getD_suppFrom_lt gsR s1 m (by omega),
            hs1_eq, ← hs, getD_suppFrom_or2, hok1.2.2.1, hok2.2.2.1, hmap_fst,
            List.toFinset_append, Finset.union_biUnion]
      have hs_ag : ∀ u < m, (suppFrom (g0 :: gsR) s).getD u ∅ = s.getD u ∅ := fun u hu => by
        rw [getD_suppFrom_lt _ s u (by omega)]
      have hlv_ag : ∀ u < m, (levelFrom (g0 :: gsR) lv).getD u 0 = lv.getD u 0 := fun u hu => by
        rw [getD_levelFrom_lt _ lv u (by omega)]
      have hm_le : m ≤ m + (g0 :: gsR).length := Nat.le_add_right _ _
      refine ⟨hm_lt, hlv_m, hs_m, fun p hp => ?_⟩
      rw [hmap_fst, List.toFinset_append]
      rcases List.mem_append.mp hp with hp1 | hp2
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp1
        obtain ⟨hc1, hc2, hsib, hus⟩ := hok1.2.2.2 q hq
        have hsub : r + 1 - (chunks.getD q.1 (0, [])).1 = (r - (chunks.getD q.1 (0, [])).1) + 1 := by omega
        dsimp only
        refine ⟨hc1, by omega, ?_, ?_⟩
        · rw [hsub]
          exact sibOk_append_root hsib hm_le (lt_of_lt_of_le hok2.1 hm_le) (by omega)
            (levelFrom (g0 :: gsR) lv) hlv_ag (by rw [hlv_ag w2 hok2.1]; have := hok2.2.1; omega)
        · rw [unionSupp_append, unionSupp_cons, unionSupp_nil, Finset.union_empty,
              unionSupp_congr _ s q.2 (fun u hu => hs_ag u (hsib.2.1 u hu)),
              hs_ag w2 hok2.1, hus, hok2.2.2.1]
          have hnot2 : q.1 ∉ (l2.map Prod.fst).toFinset := by
            rw [List.mem_toFinset]
            exact hdisj12 q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩)
          rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hnot2, Finset.union_biUnion]
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp2
        obtain ⟨hc1, hc2, hsib, hus⟩ := hok2.2.2.2 q hq
        have hsub : r + 1 - (chunks.getD q.1 (0, [])).1 = (r - (chunks.getD q.1 (0, [])).1) + 1 := by omega
        dsimp only
        refine ⟨hc1, by omega, ?_, ?_⟩
        · rw [hsub]
          exact sibOk_append_root hsib hm_le (lt_of_lt_of_le hok1.1 hm_le) (by omega)
            (levelFrom (g0 :: gsR) lv) hlv_ag (by rw [hlv_ag w1 hok1.1]; have := hok1.2.1; omega)
        · rw [unionSupp_append, unionSupp_cons, unionSupp_nil, Finset.union_empty,
              unionSupp_congr _ s q.2 (fun u hu => hs_ag u (hsib.2.1 u hu)),
              hs_ag w1 hok1.1, hus, hok1.2.2.1]
          have hnot1 : q.1 ∉ (l1.map Prod.fst).toFinset := by
            rw [List.mem_toFinset]
            intro h1; exact hdisj12 q.1 h1 (List.mem_map.mpr ⟨q, hq, rfl⟩)
          rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hnot1, Finset.union_biUnion, Finset.union_comm]
    · -- Rest node from IH
      have hres := ih.2.2 nd hmemR
      have hlen_eq : m + (g0 :: gsR).length = m + 1 + gsR.length := by simp; omega
      rw [hlen_eq, hsp, suppFrom_append, ← hs1_eq, levelFrom_append, ← hlv1_eq]
      exact hres

private lemma exists_kraftStage {n h : ℕ}
    (chunks : List (ℕ × List (Fin n))) (roots : List ℕ)
    (hch_le : ∀ p ∈ chunks, p.1 ≤ h)
    (hsum_lt : (chunks.map (fun p => 2 ^ p.1)).sum ≤ 2 ^ (h + 1))
    (m0 : ℕ) (s0 : List (Finset (Fin (2 * n)))) (lv0 : List ℕ)
    (hs0 : s0.length = m0) (hlv0 : lv0.length = m0) (hAll0 : AllLvLe (h + 1) lv0)
    (hrlen : roots.length = chunks.length) (hrlt : ∀ w ∈ roots, w < m0)
    (hrlv : ∀ cid < chunks.length, lv0.getD (roots.getD cid 0) 0 ≤ (chunks.getD cid (0, [])).1)
    (hrs : ∀ cid < chunks.length, s0.getD (roots.getD cid 0) ∅ = evenSet (chunks.getD cid (0, [])).2.toFinset) :
    ∀ r ≤ h + 1,
      let entered := (List.range chunks.length).filter (fun cid => decide ((chunks.getD cid (0, [])).1 < r))
      let tailW := (((List.range chunks.length).filter (fun cid => decide (r ≤ (chunks.getD cid (0, [])).1))).map
        (fun cid => 2 ^ (chunks.getD cid (0, [])).1)).sum
      ∃ (gs : List Gate) (carry : List (ℕ × List (ℕ × List ℕ))),
        gs.length + carry.length = entered.length ∧
        carry.length * 2 ^ r + tailW ≤ 2 ^ (h + 1) ∧
        OR2Good m0 gs ∧ AllLvLe (h + 1) (levelFrom gs lv0) ∧
        (flatCids carry).Nodup ∧
        (∀ cid, cid ∈ flatCids carry ↔ cid < chunks.length ∧ (chunks.getD cid (0, [])).1 < r) ∧
        (∀ nd ∈ carry, NodeOk (h + 1) r (m0 + gs.length) chunks (suppFrom gs s0) (levelFrom gs lv0) nd) := by
  -- Helper: sum of 2^(L cid) over range chunks.length equals chunks.map (2^p.1).sum
  have hsum_range : ((List.range chunks.length).map (fun cid => 2 ^ (chunks.getD cid (0, [])).1)).sum =
      (chunks.map (fun p => 2 ^ p.1)).sum := by
    have hmap : (List.range chunks.length).map (fun cid => 2 ^ (chunks.getD cid (0, [])).1) =
        chunks.map (fun p => 2 ^ p.1) := by
      apply List.ext_getElem (by simp)
      intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range]
      rw [getD_eq_getElem_of_lt chunks i (0, []) (by simpa using hi2)]
    rw [hmap]
  intro r; induction r with
  | zero =>
    intro _
    refine ⟨[], [], ?_, ?_, or2Good_nil m0, hAll0, by simp [flatCids],
      fun cid => by simp [flatCids], fun _ h => by simp at h⟩
    · have hemp : (List.range chunks.length).filter (fun cid => decide ((chunks.getD cid (0, [])).1 < 0)) = [] := by
        rw [List.filter_eq_nil_iff]; intro _ _; simp
      simp [hemp]
    · have hall : (List.range chunks.length).filter (fun cid => decide (0 ≤ (chunks.getD cid (0, [])).1)) =
          List.range chunks.length := by
        rw [List.filter_eq_self]; intro _ _; simp
      simp only [List.length_nil, zero_mul, zero_add, hall, hsum_range]
      exact hsum_lt
  | succ r ih =>
    intro hr
    obtain ⟨gs1, carry1, hlen1, hwt1, hgood1, hAll1, hnd1, hmem1, hok1⟩ := ih (by omega)
    obtain ⟨m1, hm1_eq⟩ := opaque_eq (m0 + gs1.length)
    obtain ⟨s1, hs1_eq⟩ := opaque_eq (suppFrom gs1 s0)
    obtain ⟨lv1, hlv1_eq⟩ := opaque_eq (levelFrom gs1 lv0)
    have hs1_len : s1.length = m1 := by rw [hs1_eq, length_suppFrom, hs0, hm1_eq]
    have hlv1_len : lv1.length = m1 := by rw [hlv1_eq, length_levelFrom, hlv0, hm1_eq]
    let newCids := (List.range chunks.length).filter (fun cid => decide ((chunks.getD cid (0, [])).1 = r))
    let newNodes : List (ℕ × List (ℕ × List ℕ)) := newCids.map (fun cid => (roots.getD cid 0, [(cid, [])]))
    let cur := carry1 ++ newNodes
    -- Prove newNodes flatCids = newCids
    have hflat_new : flatCids newNodes = newCids := by
      have haux : ∀ l : List ℕ, flatCids (l.map (fun cid => (roots.getD cid 0, [(cid, [])]))) = l := by
        intro l; induction l with
        | nil => rfl
        | cons a tl ihl =>
          dsimp only [flatCids] at ihl ⊢
          simp only [List.map_cons, List.flatMap_cons, List.cons_append, List.nil_append]
          exact congrArg (a :: ·) ihl
      exact haux newCids
    have hnd_cur : (flatCids cur).Nodup := by
      dsimp only [cur, flatCids]; rw [List.flatMap_append]
      change (flatCids carry1 ++ flatCids newNodes).Nodup
      rw [hflat_new, List.nodup_append]
      refine ⟨hnd1, List.Nodup.filter _ List.nodup_range, fun cid1 h1 cid2 h2 heq => ?_⟩
      subst heq
      have ha := (hmem1 cid1).mp h1
      have hb := (List.mem_filter.mp h2).2
      simp only [decide_eq_true_eq] at hb; omega
    have hok_cur : ∀ nd ∈ cur, NodeOk (h + 1) r m1 chunks s1 lv1 nd := by
      intro nd hnd
      rcases List.mem_append.mp hnd with h1 | h2
      · rw [hm1_eq, hs1_eq, hlv1_eq]; exact hok1 nd h1
      · obtain ⟨cid, hcid, rfl⟩ := List.mem_map.mp h2
        have hcm := List.mem_filter.mp hcid
        have hclt : cid < chunks.length := List.mem_range.mp hcm.1
        have hceq : (chunks.getD cid (0, [])).1 = r := by simpa using hcm.2
        have hwlt0 : roots.getD cid 0 < m0 := hrlt _ (getD_mem_of_lt roots cid 0 (by omega))
        refine ⟨lt_of_lt_of_le hwlt0 (by rw [hm1_eq]; exact Nat.le_add_right _ _), ?_, ?_, fun p hp => ?_⟩
        · rw [hlv1_eq, getD_levelFrom_lt gs1 lv0 _ (by rw [hlv0]; exact hwlt0)]
          have := hrlv cid hclt; rw [hceq] at this; omega
        · rw [hs1_eq, getD_suppFrom_lt gs1 s0 _ (by rw [hs0]; exact hwlt0), hrs cid hclt]; simp
        · simp only [List.mem_singleton] at hp; subst hp
          refine ⟨hclt, by rw [hceq], sibOk_nil (h + 1) _ _ m1 lv1, ?_⟩
          simp [unionSupp_nil]
    have hp := pairList_props (h + 1) r (by omega) chunks cur m1 s1 lv1 hs1_len hlv1_len
      (by rw [hlv1_eq]; exact hAll1) hnd_cur hok_cur
    have hpl := pairList_lengths cur m1
    obtain ⟨gs2, hgs2_eq⟩ := opaque_eq (pairList cur m1).1
    obtain ⟨carry2, hcarry2_eq⟩ := opaque_eq (pairList cur m1).2
    dsimp only at hp
    rw [← hgs2_eq, ← hcarry2_eq] at hp hpl
    -- Count relations for entered and tailW
    have hent_step : ((List.range chunks.length).filter (fun cid => decide ((chunks.getD cid (0, [])).1 < r + 1))).length =
        ((List.range chunks.length).filter (fun cid => decide ((chunks.getD cid (0, [])).1 < r))).length + newCids.length := by
      have haux : ∀ l : List ℕ,
          (l.filter (fun cid => decide ((chunks.getD cid (0, [])).1 < r + 1))).length =
          (l.filter (fun cid => decide ((chunks.getD cid (0, [])).1 < r))).length +
          (l.filter (fun cid => decide ((chunks.getD cid (0, [])).1 = r))).length := by
        intro l; induction l with
        | nil => simp
        | cons a tl ihl =>
          simp only [List.filter_cons]
          by_cases h1 : (chunks.getD a (0, [])).1 < r
          · have h2 : (chunks.getD a (0, [])).1 < r + 1 := by omega
            have h3 : (chunks.getD a (0, [])).1 ≠ r := by omega
            rw [decide_eq_true h1, decide_eq_true h2, decide_eq_false h3]
            simp only [↓reduceIte, Bool.false_eq_true, List.length_cons, ihl]; omega
          · by_cases h3 : (chunks.getD a (0, [])).1 = r
            · have h2 : (chunks.getD a (0, [])).1 < r + 1 := by omega
              rw [decide_eq_false h1, decide_eq_true h2, decide_eq_true h3]
              simp only [↓reduceIte, Bool.false_eq_true, List.length_cons, ihl]; omega
            · have h2 : ¬((chunks.getD a (0, [])).1 < r + 1) := by omega
              rw [decide_eq_false h1, decide_eq_false h2, decide_eq_false h3]
              simp only [↓reduceIte, Bool.false_eq_true]; exact ihl
      exact haux (List.range chunks.length)
    have htail_step : (((List.range chunks.length).filter (fun cid => decide (r ≤ (chunks.getD cid (0, [])).1))).map
          (fun cid => 2 ^ (chunks.getD cid (0, [])).1)).sum =
        newCids.length * 2 ^ r +
        (((List.range chunks.length).filter (fun cid => decide (r + 1 ≤ (chunks.getD cid (0, [])).1))).map
          (fun cid => 2 ^ (chunks.getD cid (0, [])).1)).sum := by
      have haux : ∀ l : List ℕ,
          ((l.filter (fun cid => decide (r ≤ (chunks.getD cid (0, [])).1))).map
            (fun cid => 2 ^ (chunks.getD cid (0, [])).1)).sum =
          (l.filter (fun cid => decide ((chunks.getD cid (0, [])).1 = r))).length * 2 ^ r +
          ((l.filter (fun cid => decide (r + 1 ≤ (chunks.getD cid (0, [])).1))).map
            (fun cid => 2 ^ (chunks.getD cid (0, [])).1)).sum := by
        intro l; induction l with
        | nil => simp
        | cons a tl ihl =>
          simp only [List.filter_cons]
          by_cases h1 : (chunks.getD a (0, [])).1 = r
          · have h2 : r ≤ (chunks.getD a (0, [])).1 := by omega
            have h3 : ¬(r + 1 ≤ (chunks.getD a (0, [])).1) := by omega
            rw [decide_eq_true h1, decide_eq_true h2, decide_eq_false h3]
            simp only [↓reduceIte, Bool.false_eq_true, List.map_cons, List.sum_cons, List.length_cons, h1, ihl]; ring
          · by_cases h3 : r + 1 ≤ (chunks.getD a (0, [])).1
            · have h2 : r ≤ (chunks.getD a (0, [])).1 := by omega
              rw [decide_eq_false h1, decide_eq_true h2, decide_eq_true h3]
              simp only [↓reduceIte, Bool.false_eq_true, List.map_cons, List.sum_cons, ihl]; omega
            · have h2 : ¬(r ≤ (chunks.getD a (0, [])).1) := by omega
              rw [decide_eq_false h1, decide_eq_false h2, decide_eq_false h3]
              simp only [↓reduceIte, Bool.false_eq_true]; exact ihl
      exact haux (List.range chunks.length)
    have htail_dvd : 2 ^ (r + 1) ∣
        (((List.range chunks.length).filter (fun cid => decide (r + 1 ≤ (chunks.getD cid (0, [])).1))).map
          (fun cid => 2 ^ (chunks.getD cid (0, [])).1)).sum := by
      have haux : ∀ l : List ℕ,
          (∀ cid ∈ l, r + 1 ≤ (chunks.getD cid (0, [])).1) →
          2 ^ (r + 1) ∣ (l.map (fun cid => 2 ^ (chunks.getD cid (0, [])).1)).sum := by
        intro l; induction l with
        | nil => intro _; simp
        | cons a tl ihl =>
          intro hall; simp only [List.map_cons, List.sum_cons]
          exact dvd_add (Nat.pow_dvd_pow 2 (hall a List.mem_cons_self))
            (ihl fun x hx => hall x (List.mem_cons_of_mem a hx))
      exact haux _ fun cid hc => by simpa using (List.mem_filter.mp hc).2
    -- Kraft ceiling step!
    have hwt2 : carry2.length * 2 ^ (r + 1) +
        (((List.range chunks.length).filter (fun cid => decide (r + 1 ≤ (chunks.getD cid (0, [])).1))).map
          (fun cid => 2 ^ (chunks.getD cid (0, [])).1)).sum ≤ 2 ^ (h + 1) := by
      obtain ⟨S, hSeq⟩ := htail_dvd
      have hT : 2 ^ (h + 1) = 2 ^ (r + 1) * 2 ^ (h - r) := by rw [← pow_add]; congr 1; omega
      have h2r1 : 2 ^ (r + 1) = 2 ^ r * 2 := pow_succ 2 r
      rw [htail_step, hSeq, hT] at hwt1
      have hmul_le : 2 ^ r * (carry1.length + newCids.length + 2 * S) ≤ 2 ^ r * (2 * 2 ^ (h - r)) := by
        calc 2 ^ r * (carry1.length + newCids.length + 2 * S)
            = carry1.length * 2 ^ r + (newCids.length * 2 ^ r + (2 ^ r * 2) * S) := by ring
          _ = carry1.length * 2 ^ r + (newCids.length * 2 ^ r + 2 ^ (r + 1) * S) := by rw [← h2r1]
          _ ≤ 2 ^ (r + 1) * 2 ^ (h - r) := hwt1
          _ = 2 ^ r * (2 * 2 ^ (h - r)) := by rw [h2r1]; ring
      have hcur_le : cur.length + 2 * S ≤ 2 * 2 ^ (h - r) := by
        have h1 := Nat.le_of_mul_le_mul_left hmul_le (Nat.pow_pos (by omega))
        have hcl : cur.length = carry1.length + newCids.length := by simp [cur, newNodes]
        omega
      have hc2_le : carry2.length + S ≤ 2 ^ (h - r) := by omega
      rw [hSeq, hT]
      calc carry2.length * 2 ^ (r + 1) + 2 ^ (r + 1) * S
          = 2 ^ (r + 1) * (carry2.length + S) := by ring
        _ ≤ 2 ^ (r + 1) * 2 ^ (h - r) := Nat.mul_le_mul_left _ hc2_le
    have hflat2 : flatCids carry2 = flatCids cur := by rw [hcarry2_eq]; exact flatCids_pairList cur m1
    refine ⟨gs1 ++ gs2, carry2,
      by rw [List.length_append, hent_step]
         have hcl : cur.length = carry1.length + newCids.length := by simp [cur, newNodes]
         omega,
      hwt2,
      or2Good_append hgood1 (by rw [← hm1_eq]; exact hp.1),
      by rw [levelFrom_append, ← hlv1_eq]; exact hp.2.1,
      by rw [hflat2]; exact hnd_cur,
      fun cid => ?_,
      fun nd hnd => ?_⟩
    · rw [hflat2]
      have hfcur : flatCids cur = flatCids carry1 ++ flatCids newNodes := by
        dsimp only [cur, flatCids]; rw [List.flatMap_append]
      rw [hfcur, hflat_new, List.mem_append, hmem1 cid, List.mem_filter, List.mem_range]
      simp only [decide_eq_true_eq]
      omega
    · have hlen_eq : m0 + (gs1 ++ gs2).length = m1 + gs2.length := by rw [List.length_append, hm1_eq]; omega
      rw [hlen_eq, suppFrom_append, ← hs1_eq, levelFrom_append, ← hlv1_eq]
      exact hp.2.2 nd hnd

private lemma exists_kraftTreeWithSibs {n h : ℕ} (hn : 3 ≤ n)
    (chunks : List (ℕ × List (Fin n))) (roots : List ℕ)
    (hch_ok : ∀ p ∈ chunks, p.1 ≤ h ∧ p.2.length = 2 ^ p.1 ∧ p.2.Nodup)
    (hflat_nd : ((chunks.map Prod.snd).flatten).Nodup)
    (hflat_mem : ∀ i : Fin n, i ∈ (chunks.map Prod.snd).flatten)
    (hsum_n : (chunks.map (fun p => 2 ^ p.1)).sum = n)
    (hn_lt : n ≤ 2 ^ (h + 1))
    (m0 : ℕ) (s0 : List (Finset (Fin (2 * n)))) (lv0 : List ℕ)
    (hs0 : s0.length = m0) (hlv0 : lv0.length = m0) (hAll0 : AllLvLe (h + 1) lv0)
    (hrlen : roots.length = chunks.length) (hrlt : ∀ w ∈ roots, w < m0)
    (hrlv : ∀ cid < chunks.length, lv0.getD (roots.getD cid 0) 0 ≤ (chunks.getD cid (0, [])).1)
    (hrs : ∀ cid < chunks.length, s0.getD (roots.getD cid 0) ∅ = evenSet (chunks.getD cid (0, [])).2.toFinset) :
    ∃ (gs : List Gate) (sibOf : ℕ → List ℕ),
      gs.length ≤ chunks.length ∧ OR2Good m0 gs ∧
      AllLvLe (h + 1) (levelFrom gs lv0) ∧
      (∀ cid < chunks.length,
        let p := chunks.getD cid (0, [])
        SibOk (h + 1) p.1 (h + 1 - p.1) (levelFrom gs lv0) (sibOf cid) (m0 + gs.length) ∧
        unionSupp (suppFrom gs s0) (sibOf cid) = evenSet (Finset.univ \ p.2.toFinset)) := by
  obtain ⟨gs, carry, hlen, hwt, hgood, hAll, hnd, hmem, hok⟩ :=
    exists_kraftStage chunks roots (fun p hp => (hch_ok p hp).1) (by omega)
      m0 s0 lv0 hs0 hlv0 hAll0 hrlen hrlt hrlv hrs (h + 1) (le_refl _)
  have hent_all : ((List.range chunks.length).filter (fun cid => decide ((chunks.getD cid (0, [])).1 < h + 1))).length =
      chunks.length := by
    have hself : (List.range chunks.length).filter (fun cid => decide ((chunks.getD cid (0, [])).1 < h + 1)) =
        List.range chunks.length := by
      rw [List.filter_eq_self]
      intro cid hcid
      have hclt := List.mem_range.mp hcid
      have h1 := (hch_ok _ (getD_mem_of_lt chunks cid (0, []) hclt)).1
      exact decide_eq_true (by omega)
    rw [hself, List.length_range]
  have hchunks_pos : 0 < chunks.length := by
    by_contra h0; push_neg at h0
    have hnil : chunks = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hnil] at hsum_n; simp at hsum_n; omega
  have hcarry_le1 : carry.length ≤ 1 := by
    have hpos : 0 < 2 ^ (h + 1) := Nat.pow_pos (by omega)
    have h1 : carry.length * 2 ^ (h + 1) ≤ 1 * 2 ^ (h + 1) := by omega
    exact Nat.le_of_mul_le_mul_right h1 hpos
  have hcarry_pos : 0 < carry.length := by
    by_contra h0; push_neg at h0
    have hnil : carry = [] := List.eq_nil_of_length_eq_zero (by omega)
    have h0in : 0 ∈ flatCids carry := (hmem 0).mpr ⟨hchunks_pos, by
      have := (hch_ok _ (getD_mem_of_lt chunks 0 (0, []) hchunks_pos)).1; omega⟩
    rw [hnil] at h0in; simp [flatCids] at h0in
  obtain ⟨nd, hcarry_eq⟩ : ∃ nd, carry = [nd] := by
    cases carry with
    | nil => simp at hcarry_pos
    | cons a tl =>
      cases tl with
      | nil => exact ⟨a, rfl⟩
      | cons _ _ => simp at hcarry_le1
  have hnd_ok := hok nd (by rw [hcarry_eq]; exact List.mem_cons_self)
  have hflat_eq : flatCids carry = nd.2.map Prod.fst := by rw [hcarry_eq]; simp [flatCids]
  have hleaves_mem : ∀ cid < chunks.length, ∃ sib, (cid, sib) ∈ nd.2 := by
    intro cid hcid
    have h1 : cid ∈ nd.2.map Prod.fst := by
      rw [← hflat_eq, hmem cid]
      exact ⟨hcid, by have := (hch_ok _ (getD_mem_of_lt chunks cid (0, []) hcid)).1; omega⟩
    obtain ⟨p, hp, hpf⟩ := List.mem_map.mp h1
    exact ⟨p.2, by rwa [← hpf]⟩
  have hleaves_toFinset : (nd.2.map Prod.fst).toFinset = Finset.range chunks.length := by
    ext cid; rw [List.mem_toFinset, ← hflat_eq, hmem cid, Finset.mem_range]
    constructor
    · exact fun h => h.1
    · intro h; exact ⟨h, by have := (hch_ok _ (getD_mem_of_lt chunks cid (0, []) h)).1; omega⟩
  -- Pairwise disjointness of chunks.getD cid1 and chunks.getD cid2 for cid1 ≠ cid2
  have hchunk_disj : ∀ cid1 cid2 : ℕ, cid1 < chunks.length → cid2 < chunks.length → cid1 ≠ cid2 →
      ∀ j : Fin n, j ∈ (chunks.getD cid1 (0, [])).2 → j ∉ (chunks.getD cid2 (0, [])).2 := by
    intro cid1 cid2 h1 h2 hne j hj1 hj2
    have hpw := (List.nodup_flatten.mp hflat_nd).2
    have hget1 : (chunks.map Prod.snd)[cid1]'(by simp; exact h1) = (chunks.getD cid1 (0, [])).2 := by
      rw [List.getElem_map, getD_eq_getElem_of_lt chunks cid1 (0, []) h1]
    have hget2 : (chunks.map Prod.snd)[cid2]'(by simp; exact h2) = (chunks.getD cid2 (0, [])).2 := by
      rw [List.getElem_map, getD_eq_getElem_of_lt chunks cid2 (0, []) h2]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hdisj := (List.pairwise_iff_getElem.mp hpw) cid1 cid2 (by simp; exact h1) (by simp; exact h2) hlt
      rw [hget1, hget2] at hdisj; exact hdisj hj1 hj2
    · have hdisj := (List.pairwise_iff_getElem.mp hpw) cid2 cid1 (by simp; exact h2) (by simp; exact h1) hgt
      rw [hget1, hget2] at hdisj; exact hdisj hj2 hj1
  classical
  let sibOf : ℕ → List ℕ := fun cid =>
    if h : cid < chunks.length then Classical.choose (hleaves_mem cid h) else []
  refine ⟨gs, sibOf, by omega, hgood, hAll, fun cid hcid => ?_⟩
  have hmem_p : (cid, sibOf cid) ∈ nd.2 := by
    dsimp only [sibOf]; rw [dif_pos hcid]; exact Classical.choose_spec (hleaves_mem cid hcid)
  obtain ⟨_, _, hsib, hus⟩ := hnd_ok.2.2.2 (cid, sibOf cid) hmem_p
  refine ⟨hsib, ?_⟩
  rw [hus, hleaves_toFinset]
  ext l
  simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_range, evenSet, Finset.mem_image,
    Finset.mem_sdiff, Finset.mem_univ, true_and, List.mem_toFinset]
  constructor
  · rintro ⟨cid', ⟨hne, hcid'⟩, j, hj, rfl⟩
    exact ⟨j, hchunk_disj cid' cid hcid' hcid hne j hj, rfl⟩
  · rintro ⟨j, hj_not, rfl⟩
    obtain ⟨X, hXmem, hjX⟩ := List.mem_flatten.mp (hflat_mem j)
    obtain ⟨cid', hcid', hXeq⟩ := List.mem_iff_getElem.mp hXmem
    have hcid'_lt : cid' < chunks.length := by simp at hcid'; exact hcid'
    have hXeq' : (chunks.getD cid' (0, [])).2 = X := by
      rw [← hXeq, List.getElem_map, getD_eq_getElem_of_lt chunks cid' (0, []) hcid'_lt]
    have hj' : j ∈ (chunks.getD cid' (0, [])).2 := by rwa [hXeq']
    have hne : cid' ≠ cid := fun heq => hj_not (heq ▸ hj')
    exact ⟨cid', ⟨hne, hcid'_lt⟩, j, hj', rfl⟩

-- =====================================================================
-- Section 5: Sparse Depth-(h + 1) Completion & Final Theorem L_lib_1902
-- =====================================================================

private lemma buildChainList_chunks_props {n h : ℕ} (chunks : List (ℕ × List (Fin n)))
    (inWs : List (List ℕ)) (sibOf : ℕ → List ℕ)
    (m0 : ℕ) (lv0 : List ℕ) :
    ∀ (cids : List ℕ) (m : ℕ)
      (s : List (Finset (Fin (2 * n)))) (lv : List ℕ),
      m0 ≤ m → s.length = m → lv.length = m → AllLvLe (h + 1) lv →
      (∀ u < m0, lv.getD u 0 = lv0.getD u 0) →
      (∀ cid ∈ cids,
        let p := chunks.getD cid (0, [])
        let wL := inWs.getD cid []
        wL.length = p.2.length ∧ (∀ w ∈ wL, w < m0) ∧
        (∀ a < p.2.length, lv.getD (wL.getD a 0) 0 ≤ p.1) ∧
        SibOk (h + 1) p.1 (h + 1 - p.1) lv0 (sibOf cid) m0) →
      ∃ (gs : List Gate) (outW : ℕ → ℕ → ℕ),
        gs.length ≤ (cids.map (fun cid =>
          (chunks.getD cid (0, [])).2.length * (h + 1 - (chunks.getD cid (0, [])).1))).sum ∧
        OR2Good m gs ∧ AllLvLe (h + 1) (levelFrom gs lv) ∧
        (∀ cid ∈ cids, ∀ a < (chunks.getD cid (0, [])).2.length,
          outW cid a < m + gs.length ∧
          (suppFrom gs s).getD (outW cid a) ∅ =
            s.getD ((inWs.getD cid []).getD a 0) ∅ ∪ unionSupp s (sibOf cid)) := by
  intro cids; induction cids with
  | nil =>
    intro m s lv _ _ _ hAll _ _
    exact ⟨[], fun _ _ => 0, by simp, or2Good_nil m, hAll, fun _ h => by simp at h⟩
  | cons cid rest ih =>
    intro m s lv hm hs hlv hAll hag hok
    have hcur := hok cid List.mem_cons_self
    let p := chunks.getD cid (0, [])
    let wL := inWs.getD cid []
    let tasks : List (ℕ × List ℕ) := List.ofFn (fun a : Fin p.2.length => (wL.getD a.val 0, sibOf cid))
    have htasks_len : tasks.length = p.2.length := List.length_ofFn
    have htasks_ok : ∀ q ∈ tasks, q.1 < m0 ∧ SibOk (h + 1) p.1 (h + 1 - p.1) lv0 q.2 m0 := by
      intro q hq
      obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hq
      exact ⟨hcur.2.1 _ (getD_mem_of_lt wL a.val 0 (by rw [hcur.1]; exact a.isLt)), hcur.2.2.2⟩
    have hcl := buildChainList_props (n := n) (h + 1) p.1 (h + 1 - p.1) m0 lv0 tasks m hm htasks_ok
    obtain ⟨gs1, hgs1_eq⟩ := opaque_eq (buildChainList tasks m).1
    obtain ⟨ws1, hws1_eq⟩ := opaque_eq (buildChainList tasks m).2
    dsimp only at hcl
    rw [← hgs1_eq, ← hws1_eq] at hcl
    have hsem1 := hcl.2.2.2.2 s lv hs hlv hAll hag (fun q hq => by
      obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hq
      exact hcur.2.2.1 a.val a.isLt)
    have hg1_le : gs1.length ≤ p.2.length * (h + 1 - p.1) := by
      rw [hcl.1]
      have hsum : (tasks.map (fun q => q.2.length)).sum = p.2.length * (sibOf cid).length := by
        have haux : ∀ l : List (ℕ × List ℕ), (∀ q ∈ l, q.2 = sibOf cid) →
            (l.map (fun q => q.2.length)).sum = l.length * (sibOf cid).length := by
          intro l; induction l with
          | nil => intro _; simp
          | cons a tl ihl =>
            intro hall; simp only [List.map_cons, List.sum_cons, List.length_cons,
              hall a List.mem_cons_self, ihl (fun x hx => hall x (List.mem_cons_of_mem a hx))]
            ring
        rw [haux tasks (fun q hq => by obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hq; rfl), htasks_len]
      rw [hsum]; exact Nat.mul_le_mul_left _ hcur.2.2.2.1
    obtain ⟨m1, hm1_eq⟩ := opaque_eq (m + gs1.length)
    obtain ⟨s1, hs1_eq⟩ := opaque_eq (suppFrom gs1 s)
    obtain ⟨lv1, hlv1_eq⟩ := opaque_eq (levelFrom gs1 lv)
    have hs1_len : s1.length = m1 := by rw [hs1_eq, length_suppFrom, hs, hm1_eq]
    have hlv1_len : lv1.length = m1 := by rw [hlv1_eq, length_levelFrom, hlv, hm1_eq]
    have hag1 : ∀ u < m0, lv1.getD u 0 = lv0.getD u 0 := fun u hu => by
      rw [hlv1_eq, getD_levelFrom_lt gs1 lv u (by omega), hag u hu]
    have hrest_ok : ∀ c ∈ rest,
        let q := chunks.getD c (0, [])
        let wL' := inWs.getD c []
        wL'.length = q.2.length ∧ (∀ w ∈ wL', w < m0) ∧
        (∀ a < q.2.length, lv1.getD (wL'.getD a 0) 0 ≤ q.1) ∧
        SibOk (h + 1) q.1 (h + 1 - q.1) lv0 (sibOf c) m0 := by
      intro c hc
      have hcp := hok c (List.mem_cons_of_mem cid hc)
      refine ⟨hcp.1, hcp.2.1, fun a ha => ?_, hcp.2.2.2⟩
      have hwlt0 : (inWs.getD c []).getD a 0 < m0 :=
        hcp.2.1 _ (getD_mem_of_lt _ a 0 (by rw [hcp.1]; exact ha))
      rw [hlv1_eq, getD_levelFrom_lt gs1 lv _ (by omega)]
      exact hcp.2.2.1 a ha
    obtain ⟨gs2, out2, hg2, hgood2, hAll2, hout2⟩ :=
      ih m1 s1 lv1 (by rw [hm1_eq]; omega) hs1_len hlv1_len (by rw [hlv1_eq]; exact hsem1.1) hag1 hrest_ok
    have hm1_le : m1 ≤ m + (gs1 ++ gs2).length := by rw [hm1_eq, List.length_append]; omega
    refine ⟨gs1 ++ gs2, fun c a => if c = cid then ws1.getD a 0 else out2 c a,
      by rw [List.length_append, List.map_cons, List.sum_cons]; dsimp only [p] at hg1_le; omega,
      or2Good_append hcl.2.1 (by rw [← hm1_eq]; exact hgood2),
      by rw [levelFrom_append, ← hlv1_eq]; exact hAll2,
      fun c hc a ha => ?_⟩
    by_cases hceq : c = cid
    · subst hceq; dsimp only; rw [if_pos rfl]
      have hwlt1 : ws1.getD a 0 < m1 := by
        rw [hm1_eq]; exact hcl.2.2.2.1 _ (getD_mem_of_lt ws1 a 0 (by rw [hcl.2.2.1, htasks_len]; exact ha))
      refine ⟨lt_of_lt_of_le hwlt1 hm1_le, ?_⟩
      rw [suppFrom_append, ← hs1_eq, getD_suppFrom_lt gs2 s1 _ (by rw [hs1_len]; exact hwlt1), hs1_eq]
      have h2 := (hsem1.2 a (by rw [htasks_len]; exact ha)).2
      have hta : tasks.getD a (0, []) = (wL.getD a 0, sibOf c) := by
        dsimp only [tasks]; exact getD_ofFn _ a _ ha
      rw [h2, hta]
    · dsimp only; rw [if_neg hceq]
      have hcr : c ∈ rest := by
        rcases List.mem_cons.mp hc with rfl | hr
        · exact absurd rfl hceq
        · exact hr
      have hcp := hok c hc
      have h2 := hout2 c hcr a ha
      refine ⟨by rw [List.length_append, ← Nat.add_assoc, ← hm1_eq]; exact h2.1, ?_⟩
      rw [suppFrom_append, ← hs1_eq, h2.2]
      have hwlt0 : (inWs.getD c []).getD a 0 < m0 :=
        hcp.2.1 _ (getD_mem_of_lt _ a 0 (by rw [hcp.1]; exact ha))
      rw [hs1_eq, getD_suppFrom_lt gs1 s _ (by omega),
          unionSupp_congr (suppFrom gs1 s) s (sibOf c)
            (fun u hu => getD_suppFrom_lt gs1 s u (by have := hcp.2.2.2.2.1 u hu; omega))]

private lemma depth_h1_sparse_completion {n h e_exp D : ℕ} (hn : 3 ≤ n) (hh : 10 ≤ h)
    (hn_eq : n + 1 = 2 ^ (h + 1)) (hD_eq : D = 2 ^ e_exp)
    (H : Finset (Fin (n / 2) × Fin (n / 2))) (hH : H ⊆ pairSet (n / 2))
    (σ : Fin (n / 2) × Fin (n / 2) → Bool)
    (hdeg : ∀ v : Fin (n / 2), hDeg H v ≤ 16 * D) :
    let P := presc (n := n) H σ
    ∃ (M : Bool → Fin n → Finset (Fin n)) (C : Circuit),
      (∀ i, P i ⊆ M false i) ∧ M false = M true ∧
      (∀ i z : Fin n, i ≠ z → ∃ j ∈ M false i, j ∈ M true z ∧ (j = i ↔ j ≠ z)) ∧
      (PEqualNP.MetaComplexity.NestedCover.ReadsBack (2 * n) C ∧
        (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
        ∀ b : Bool, ∀ i : Fin n, ∃ w < 2 * n + C.size, ∀ l : Fin (2 * n),
          (C.wires (List.ofFn (fun z : Fin (2 * n) => decide (z = l)))).getD w false =
            decide (∃ j ∈ M b i, l.val = 2 * j.val + (if j = i then 1 else 0))) ∧
      (∃ level : ℕ → ℕ, (∀ w < 2 * n, level w = 0) ∧
        ∀ j < C.size, level (2 * n + j) ≤ h + 1 ∧
          ∀ w ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs, level w < level (2 * n + j)) ∧
      C.size ≤ n * (e_exp + 18) := by
  dsimp only
  by_cases hle : h ≤ e_exp + 10
  · -- Dense regime: fullword_depth_h1 already gives C.size ≤ n * (e_exp + 13) ≤ n * (e_exp + 18)
    obtain ⟨C, hmakes, hsh, hsize⟩ := fullword_depth_h1 n h hn (by omega)
    refine ⟨fun _ _ => Finset.univ, C, fun _ _ _ => Finset.mem_univ _, rfl,
      fun i z hne => ⟨i, Finset.mem_univ _, Finset.mem_univ _, by simp [hne]⟩,
      hmakes, hsh, ?_⟩
    have hbd : n * (h + 1) + 2 ^ (h + 1) ≤ n * (e_exp + 18) + 2 := by
      have h1 : n * (h + 1) ≤ n * (e_exp + 11) := Nat.mul_le_mul_left n (by omega)
      have h2 : 2 ^ (h + 1) = n + 1 := hn_eq.symm
      have h3 : n * (e_exp + 18) = n * (e_exp + 11) + 7 * n := by ring
      omega
    omega
  · -- Sparse regime: e_exp + 10 < h
    have he_lt : e_exp + 10 < h := by omega
    obtain ⟨col, hcol⟩ := exists_proper_coloring_P (n := n) hD_eq H hH σ hdeg
    obtain ⟨chunks, hchk_ok, hflat_nd, hflat_mem, hsum_n, hdepth_sum⟩ :=
      exists_dyadic_indep_chunks hn_eq he_lt (presc H σ) col hcol
    -- Stage A: Chunk tournaments (≤ 8 * n gates)
    have hinit_s : ∀ (u : ℕ) (hu : u < 2 * n), (initSupp n).getD u ∅ = {⟨u, hu⟩} := fun u hu => by
      dsimp only [initSupp]; exact getD_ofFn _ u ∅ hu
    have hinit_lv : ∀ u < 2 * n, (initLevel n).getD u 0 = 0 := fun u hu => by
      simp [initLevel, List.getD, hu]
    obtain ⟨gs1, roots, inWs, Ts, hg1, hgood1, hrlen, hrlt, hiwlen, hAll1, hsem1⟩ :=
      exists_allChunkTournaments (h + 1) chunks (2 * n) (initSupp n) (initLevel n)
        (le_refl _) (by simp [initSupp]) (by simp [initLevel]) (allLvLe_init n (h + 1))
        hinit_s hinit_lv (fun p hp => by have := hchk_ok p hp; exact ⟨by omega, this.2.1, this.2.2.1⟩)
    obtain ⟨m1, hm1_eq⟩ := opaque_eq (2 * n + gs1.length)
    obtain ⟨s1, hs1_eq⟩ := opaque_eq (suppFrom gs1 (initSupp n))
    obtain ⟨lv1, hlv1_eq⟩ := opaque_eq (levelFrom gs1 (initLevel n))
    have hs1_len : s1.length = m1 := by rw [hs1_eq, length_suppFrom]; simp [initSupp, hm1_eq]
    have hlv1_len : lv1.length = m1 := by rw [hlv1_eq, length_levelFrom]; simp [initLevel, hm1_eq]
    -- Stage B: Kraft tree with sibling lists (≤ chunks.length ≤ n gates)
    obtain ⟨gs2, sibOf, hg2, hgood2, hAll2, hsib_ok⟩ :=
      exists_kraftTreeWithSibs (n := n) (h := h) hn chunks roots
        (fun p hp => by have := hchk_ok p hp; exact ⟨this.1, this.2.1, this.2.2.1⟩)
        hflat_nd hflat_mem hsum_n (by omega)
        m1 s1 lv1 hs1_len hlv1_len (by rw [hlv1_eq]; exact hAll1)
        hrlen (fun w hw => by rw [hm1_eq]; exact hrlt w hw)
        (fun cid hcid => by rw [hlv1_eq]; exact (hsem1 cid hcid).1)
        (fun cid hcid => by rw [hs1_eq]; exact (hsem1 cid hcid).2.1)
    obtain ⟨m2, hm2_eq⟩ := opaque_eq (m1 + gs2.length)
    obtain ⟨s2, hs2_eq⟩ := opaque_eq (suppFrom gs2 s1)
    obtain ⟨lv2, hlv2_eq⟩ := opaque_eq (levelFrom gs2 lv1)
    have hs2_len : s2.length = m2 := by rw [hs2_eq, length_suppFrom, hs1_len, hm2_eq]
    have hlv2_len : lv2.length = m2 := by rw [hlv2_eq, length_levelFrom, hlv1_len, hm2_eq]
    -- Stage C: Final chaining across all chunks (≤ n * (e_exp + 8) gates)
    obtain ⟨gs3, outW, hg3, hgood3, hAll3, hout3⟩ :=
      buildChainList_chunks_props (n := n) (h := h) chunks inWs sibOf m2 lv2
        (List.range chunks.length) m2 s2 lv2 (le_refl m2) hs2_len hlv2_len
        (by rw [hlv2_eq]; exact hAll2) (fun _ _ => rfl) (by
          intro cid hcid_mem
          have hcid := List.mem_range.mp hcid_mem
          have h1 := hsem1 cid hcid
          have h2 := hsib_ok cid hcid
          refine ⟨h1.2.2.1,
            fun w hw => lt_of_lt_of_le (b := m1) (by rw [hm1_eq]; exact h1.2.2.2.1 w hw) (by rw [hm2_eq]; exact Nat.le_add_right _ _),
            fun a ha => ?_,
            by rw [hlv2_eq, hm2_eq]; exact h2.1⟩
          have hwlt1 : (inWs.getD cid []).getD a 0 < m1 := by
            rw [hm1_eq]; exact h1.2.2.2.1 _ (getD_mem_of_lt _ a 0 (by rw [h1.2.2.1]; exact ha))
          rw [hlv2_eq, getD_levelFrom_lt gs2 lv1 _ (by rw [hlv1_len]; exact hwlt1), hlv1_eq]
          exact h1.2.2.2.2.2.2.1 ⟨a, ha⟩)
    -- Map each vertex i : Fin n to its unique (cid, a)
    have hloc : ∀ i : Fin n, ∃ cid, ∃ hcid : cid < chunks.length,
        ∃ a : Fin (chunks.getD cid (0, [])).2.length, (chunks.getD cid (0, [])).2[a] = i := by
      intro i
      obtain ⟨X, hXmem, hiX⟩ := List.mem_flatten.mp (hflat_mem i)
      obtain ⟨cid, hcid, hXeq⟩ := List.mem_iff_getElem.mp hXmem
      have hcid_lt : cid < chunks.length := by simp at hcid; exact hcid
      have hXeq' : (chunks.getD cid (0, [])).2 = X := by
        rw [← hXeq, List.getElem_map, getD_eq_getElem_of_lt chunks cid (0, []) hcid_lt]
      rw [← hXeq'] at hiX
      obtain ⟨a, ha, haeq⟩ := List.mem_iff_getElem.mp hiX
      exact ⟨cid, hcid_lt, ⟨a, ha⟩, haeq⟩
    classical
    let cidOf : Fin n → ℕ := fun i => Classical.choose (hloc i)
    have hcidOf_lt : ∀ i : Fin n, cidOf i < chunks.length := fun i =>
      Classical.choose (Classical.choose_spec (hloc i))
    let aOf : ∀ i : Fin n, Fin (chunks.getD (cidOf i) (0, [])).2.length := fun i =>
      Classical.choose (Classical.choose_spec (Classical.choose_spec (hloc i)))
    have haOf_eq : ∀ i : Fin n, (chunks.getD (cidOf i) (0, [])).2[aOf i] = i := fun i =>
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hloc i)))
    have hchunk_mem : ∀ i : Fin n, i ∈ (chunks.getD (cidOf i) (0, [])).2 := fun i => by
      have hm : (chunks.getD (cidOf i) (0, [])).2[aOf i] ∈ (chunks.getD (cidOf i) (0, [])).2 :=
        List.getElem_mem (aOf i).isLt
      rwa [haOf_eq i] at hm
    -- Define completion row R i = T(cidOf i, aOf i) ∪ (univ \ X_{cidOf i})
    let R : Fin n → Finset (Fin n) := fun i =>
      Ts (cidOf i) (hcidOf_lt i) (aOf i) ∪ (Finset.univ \ (chunks.getD (cidOf i) (0, [])).2.toFinset)
    have hi_in_R : ∀ i : Fin n, i ∈ R i := fun i => by
      have h1 := (hsem1 (cidOf i) (hcidOf_lt i)).2.2.2.2.1 (aOf i)
      rw [haOf_eq i] at h1
      exact Finset.mem_union_left _ h1.1
    have hPR : ∀ i : Fin n, presc H σ i ⊆ R i := by
      intro i j hj
      by_cases hji : j = i
      · subst hji; exact hi_in_R j
      · by_cases hmemX : j ∈ (chunks.getD (cidOf i) (0, [])).2
        · exfalso
          have hind := (hchk_ok _ (getD_mem_of_lt chunks (cidOf i) (0, []) (hcidOf_lt i))).2.2.2
          exact hind i (hchunk_mem i) j hmemX (Ne.symm hji) hj
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, by simpa using hmemX⟩)
    have hsame_tourn : ∀ (c1 c2 : ℕ) (hc : c1 = c2) (h1 : c1 < chunks.length) (h2 : c2 < chunks.length)
        (a1 : Fin (chunks.getD c1 (0, [])).2.length) (a2 : Fin (chunks.getD c2 (0, [])).2.length),
        (chunks.getD c1 (0, [])).2[a1] ≠ (chunks.getD c2 (0, [])).2[a2] →
        (chunks.getD c2 (0, [])).2[a2] ∈ Ts c1 h1 a1 ∨ (chunks.getD c1 (0, [])).2[a1] ∈ Ts c2 h2 a2 := by
      intro c1 c2 hc h1 h2 a1 a2 hne
      subst hc
      have hne_a : a1 ≠ a2 := fun h => hne (by rw [h])
      exact (hsem1 c1 h1).2.2.2.2.2.1 a1 a2 hne_a
    have hfits : ∀ i z : Fin n, i ≠ z → ∃ j ∈ R i, j ∈ R z ∧ (j = i ↔ j ≠ z) := by
      intro i z hne
      by_cases hsame : cidOf i = cidOf z
      · have htourn := hsame_tourn (cidOf i) (cidOf z) hsame (hcidOf_lt i) (hcidOf_lt z) (aOf i) (aOf z)
          (by rw [haOf_eq i, haOf_eq z]; exact hne)
        rw [haOf_eq i, haOf_eq z] at htourn
        rcases htourn with hz_in | hi_in
        · exact ⟨z, Finset.mem_union_left _ hz_in, hi_in_R z, by simp [hne.symm]⟩
        · exact ⟨i, hi_in_R i, Finset.mem_union_left _ hi_in, by simp [hne]⟩
      · have hz_not : z ∉ (chunks.getD (cidOf i) (0, [])).2 := by
          intro hm
          have hpw := (List.nodup_flatten.mp hflat_nd).2
          have h1 := hcidOf_lt i; have h2 := hcidOf_lt z
          have hget1 : (chunks.map Prod.snd)[cidOf i]'(by simp; exact h1) = (chunks.getD (cidOf i) (0, [])).2 := by
            rw [List.getElem_map, getD_eq_getElem_of_lt chunks (cidOf i) (0, []) h1]
          have hget2 : (chunks.map Prod.snd)[cidOf z]'(by simp; exact h2) = (chunks.getD (cidOf z) (0, [])).2 := by
            rw [List.getElem_map, getD_eq_getElem_of_lt chunks (cidOf z) (0, []) h2]
          rcases lt_or_gt_of_ne hsame with hlt | hgt
          · have hd := (List.pairwise_iff_getElem.mp hpw) (cidOf i) (cidOf z) (by simp; exact h1) (by simp; exact h2) hlt
            rw [hget1, hget2] at hd; exact hd hm (hchunk_mem z)
          · have hd := (List.pairwise_iff_getElem.mp hpw) (cidOf z) (cidOf i) (by simp; exact h2) (by simp; exact h1) hgt
            rw [hget1, hget2] at hd; exact hd (hchunk_mem z) hm
        exact ⟨z, Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, by simpa using hz_not⟩),
          hi_in_R z, by simp [hne.symm]⟩
    -- Build final circuit C
    let gsAll := (gs1 ++ gs2) ++ gs3
    let C : Circuit := ⟨gsAll, 0⟩
    have hgood12 : OR2Good (2 * n) (gs1 ++ gs2) :=
      or2Good_append hgood1 (by rw [← hm1_eq]; exact hgood2)
    have hgoodAll : OR2Good (2 * n) gsAll :=
      or2Good_append hgood12 (by rw [List.length_append, ← Nat.add_assoc, ← hm1_eq, ← hm2_eq]; exact hgood3)
    have hAll_end : AllLvLe (h + 1) (levelFrom gsAll (initLevel n)) := by
      dsimp only [gsAll]; rw [levelFrom_append, levelFrom_append, ← hlv1_eq, ← hlv2_eq]; exact hAll3
    have hRB : PEqualNP.MetaComplexity.NestedCover.ReadsBack (2 * n) C :=
      fun j hj u hu => (hgoodAll j hj).2.2 u hu
    have hOR2 : ∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2 := by
      intro g hg
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg
      have hgj := hgoodAll j hj
      have hget : C.gates.getD j ⟨GateOp.or, []⟩ = C.gates[j] := by
        simp [List.getD, List.getElem?_eq_getElem hj]
      change (C.gates.getD j ⟨GateOp.or, []⟩).op = GateOp.or ∧
        (C.gates.getD j ⟨GateOp.or, []⟩).inputs.length = 2 ∧ _ at hgj
      rw [hget] at hgj; exact ⟨hgj.1, hgj.2.1⟩
    have hwire : ∀ b : Bool, ∀ i : Fin n, ∃ w < 2 * n + C.size, ∀ l : Fin (2 * n),
        (C.wires (List.ofFn (fun z : Fin (2 * n) => decide (z = l)))).getD w false =
          decide (∃ j ∈ R i, l.val = 2 * j.val + (if j = i then 1 else 0)) := by
      intro _ i
      let cid := cidOf i
      let a := aOf i
      have hcid_lt : cid < chunks.length := hcidOf_lt i
      have ho := hout3 cid (List.mem_range.mpr hcid_lt) a.val a.isLt
      have hw_lt : outW cid a.val < 2 * n + C.size := by
        change outW cid a.val < 2 * n + ((gs1 ++ gs2) ++ gs3).length
        simp only [List.length_append]
        have := ho.1; rw [hm2_eq, hm1_eq] at this; omega
      refine ⟨outW cid a.val, hw_lt, fun l => ?_⟩
      change (wiresFrom gsAll (List.ofFn (fun z : Fin (2 * n) => decide (z = l)))).getD (outW cid a.val) false = _
      rw [wiresFrom_unit_eq_supp gsAll hgoodAll l _ hw_lt]
      have hsupp : (suppFrom gsAll (initSupp n)).getD (outW cid a.val) ∅ = targetSet i (R i) := by
        dsimp only [gsAll]
        rw [suppFrom_append, suppFrom_append, ← hs1_eq, ← hs2_eq, ho.2]
        have h1 := hsem1 cid hcid_lt
        have hwlt1 : (inWs.getD cid []).getD a.val 0 < m1 := by
          rw [hm1_eq]; exact h1.2.2.2.1 _ (getD_mem_of_lt _ a.val 0 (by rw [h1.2.2.1]; exact a.isLt))
        have hin_s : s2.getD ((inWs.getD cid []).getD a.val 0) ∅ =
            targetSet i (Ts cid hcid_lt a) := by
          rw [hs2_eq, getD_suppFrom_lt gs2 s1 _ (by rw [hs1_len]; exact hwlt1), hs1_eq,
              h1.2.2.2.2.2.2.2 a, haOf_eq i]
        have hsib_s : unionSupp s2 (sibOf cid) =
            evenSet (Finset.univ \ (chunks.getD cid (0, [])).2.toFinset) := by
          rw [hs2_eq]; exact (hsib_ok cid hcid_lt).2
        rw [hin_s, hsib_s]
        have hiT : i ∈ Ts cid hcid_lt a := by
          have := (h1.2.2.2.2.1 a).1; rwa [haOf_eq i] at this
        have hiU : i ∉ Finset.univ \ (chunks.getD cid (0, [])).2.toFinset := by
          rw [Finset.mem_sdiff, not_and_or]; right; rw [not_not, List.mem_toFinset]; exact hchunk_mem i
        exact targetSet_union_evenSet i _ _ hiT hiU
      rw [hsupp]
      by_cases hmem : l ∈ targetSet i (R i)
      · rw [decide_eq_true hmem, decide_eq_true ((mem_targetSet_iff i (R i) l).mp hmem)]
      · rw [decide_eq_false hmem, decide_eq_false (fun hx => hmem ((mem_targetSet_iff i (R i) l).mpr hx))]
    -- Depth bound ≤ h + 1
    let level : ℕ → ℕ := fun w => (levelFrom gsAll (initLevel n)).getD w 0
    have hlv0 : ∀ w < 2 * n, level w = 0 := fun w hw => by
      dsimp only [level]
      rw [getD_levelFrom_lt gsAll (initLevel n) w (by simp [initLevel, hw])]
      exact hinit_lv w hw
    have hlv_gate : ∀ j < C.size, level (2 * n + j) ≤ h + 1 ∧
        ∀ w ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs, level w < level (2 * n + j) := by
      intro j hj
      refine ⟨hAll_end (2 * n + j) (by rw [length_levelFrom]; simp [initLevel]; exact hj), fun w hw => ?_⟩
      have hst := levelFrom_strict_aux gsAll (initLevel n) (by simpa [initLevel] using hgoodAll) j hj w hw
      simpa [level, initLevel] using hst
    -- Size bound: ≤ 8*n + n + n*(e_exp + 8) = n*(e_exp + 17) ≤ n*(e_exp + 18)
    have hchunks_le_n : chunks.length ≤ n := by
      have haux : ∀ l : List (ℕ × List (Fin n)), l.length ≤ (l.map (fun p => 2 ^ p.1)).sum := by
        intro l; induction l with
        | nil => simp
        | cons a tl ihl =>
          simp only [List.length_cons, List.map_cons, List.sum_cons]
          have := Nat.one_le_pow a.1 2 (by omega); omega
      exact le_trans (haux chunks) (le_of_eq hsum_n)
    have hg3_le : gs3.length ≤ n * (e_exp + 8) := by
      have hmap_eq : ((List.range chunks.length).map (fun cid =>
          (chunks.getD cid (0, [])).2.length * (h + 1 - (chunks.getD cid (0, [])).1))).sum =
          (chunks.map (fun p => 2 ^ p.1 * (h + 1 - p.1))).sum := by
        have hm : (List.range chunks.length).map (fun cid =>
            (chunks.getD cid (0, [])).2.length * (h + 1 - (chunks.getD cid (0, [])).1)) =
            chunks.map (fun p => 2 ^ p.1 * (h + 1 - p.1)) := by
          apply List.ext_getElem (by simp)
          intro i hi1 hi2
          simp only [List.getElem_map, List.getElem_range]
          have hilt : i < chunks.length := by simpa using hi2
          rw [getD_eq_getElem_of_lt chunks i (0, []) hilt]
          have hpi := (hchk_ok chunks[i] (List.getElem_mem hilt)).2.1
          rw [hpi]
        rw [hm]
      rw [hmap_eq] at hg3
      exact le_trans hg3 hdepth_sum
    have hsize : C.size ≤ n * (e_exp + 18) := by
      change ((gs1 ++ gs2) ++ gs3).length ≤ n * (e_exp + 18)
      simp only [List.length_append]
      rw [hsum_n] at hg1
      have h17 : 8 * n + n + n * (e_exp + 8) = n * (e_exp + 17) := by ring
      have h18 : n * (e_exp + 17) ≤ n * (e_exp + 18) := Nat.mul_le_mul_left n (by omega)
      omega
    exact ⟨fun _ => R, C, hPR, rfl, hfits, ⟨hRB, hOR2, hwire⟩, ⟨level, hlv0, hlv_gate⟩, hsize⟩

end P4

end PEqualNP.Outside.L_lib_1902

theorem PEqualNP.Outside.L_lib_1902 :
∀ n : Nat, 3 ≤ n →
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
  ∀ h e : Nat, 10 ≤ h → n+1 = 2^(h+1) →
    let D := 2^e
    32*(h+1) ≤ D → n*D ≤ (n/2).choose 2 →
    ∃ P : Fin n → Finset (Fin n), (∀ i, i ∈ P i) ∧
      Finset.univ.sum (fun i : Fin n => ((P i).erase i).card) = 4*n*D ∧
      (∀ i, ((P i).erase i).card ≤ 32*D ∧
        ((Finset.univ : Finset (Fin n)).filter (fun z => z ≠ i ∧ i ∈ P z)).card ≤ 32*D) ∧
      (∃ M C, (∀ i, P i ⊆ M false i) ∧ M false = M true ∧ fits M ∧ makes M C ∧ shallow C h) ∧
      (∀ M C, (∀ i, P i ⊆ M false i) → fits M → makes M C → shallow C (h+1) →
        D^n ≤ 2^C.size * (16*(h+1)^2)^n) ∧
      ∃ M C, (∀ i, P i ⊆ M false i) ∧ M false = M true ∧ fits M ∧ makes M C ∧
        shallow C (h+1) ∧ C.size ≤ n*(e+18) := by
  intro n hn fits makes shallow h e hh hn_eq D hD_lo hD_hi
  obtain ⟨H, hH, hdeg, σ, hself, hsum, hloc, ⟨A, hPA, hAfits, CA, hCAmakes, hCAsh⟩, hlb⟩ :=
    PEqualNP.Outside.L_lib_1902.P2.L_lib_1902_presc n h D hh hn_eq hD_lo hD_hi
  have hHsub : H ⊆ PEqualNP.Outside.L_lib_1902.P2.pairSet (n / 2) := (Finset.mem_powersetCard.mp hH).1
  refine ⟨PEqualNP.Outside.L_lib_1902.P2.presc H σ, hself, hsum, hloc,
    ⟨fun _ => A, CA, hPA, rfl, hAfits, hCAmakes, hCAsh⟩, ?_, ?_⟩
  · intro M C hPM _ hmakes hsh
    obtain ⟨hPartA, hPartB_fn⟩ := hlb M C hPM hmakes
    exact PEqualNP.Outside.L_lib_1902.P3.L_lib_1902_depth_h1_lb hh hn_eq hD_hi
      (PEqualNP.Outside.L_lib_1902.P2.presc H σ) hself M C hPM hPartA (hPartB_fn (h + 1) hsh)
  · exact PEqualNP.Outside.L_lib_1902.P4.depth_h1_sparse_completion hn hh hn_eq rfl H hHsub σ hdeg

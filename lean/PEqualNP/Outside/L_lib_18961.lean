import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_18961

def g (L : ℕ) (r : ZMod 3) : ℤ :=
  ∑ f : Fin L → ZMod 3, if (∀ i, f i ≠ 0) ∧ (Finset.univ : Finset (Fin L)).sum f = r then 1 else 0

lemma g_zero (r : ZMod 3) : g 0 r = if r = 0 then 1 else 0 := by
  unfold g
  rw [Fintype.sum_unique]
  by_cases h : r = 0
  · subst h; simp
  · simp [h, eq_comm]

lemma g_succ (L : ℕ) (r : ZMod 3) :
    g (L + 1) r = ∑ a : ZMod 3, if a ≠ 0 then g L (r - a) else 0 := by
  unfold g
  rw [← (Fin.consEquiv (fun _ : Fin (L + 1) => ZMod 3)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  by_cases ha : a = 0
  · subst ha
    simp only [ne_eq, not_true_eq_false, if_false]
    refine Finset.sum_eq_zero (fun f _ => ?_)
    rw [if_neg]
    rintro ⟨h, -⟩
    exact h 0 (by simp [Fin.consEquiv])
  · rw [if_pos ha]
    refine Finset.sum_congr rfl (fun f _ => ?_)
    congr 1
    apply propext
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.forall_fin_succ, Fin.cons_zero,
      Fin.cons_succ, Fin.sum_univ_succ]
    constructor
    · rintro ⟨⟨-, h1⟩, h2⟩
      exact ⟨h1, by rw [← h2]; ring⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨ha, h1⟩, by rw [h2]; ring⟩

lemma sum_three (h : ZMod 3 → ℤ) : ∑ a, h a = h 0 + h 1 + h 2 := by
  exact Fin.sum_univ_three h

lemma g_closed (L : ℕ) : ∀ r : ZMod 3,
    3 * g L r = 2 ^ L + (if r = 0 then 2 else -1) * (-1 : ℤ) ^ L := by
  induction L with
  | zero =>
    intro r
    rw [g_zero]
    by_cases h : r = 0 <;> simp [h]
  | succ L ih =>
    intro r
    rw [g_succ, sum_three]
    have h0 := ih 0
    have h1 := ih 1
    have h2 := ih 2
    simp only [show (1 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 0 by decide,
      if_true, if_false, ne_eq, not_true_eq_false, not_false_eq_true] at h1 h2 ⊢
    simp only [if_true] at h0
    rw [pow_succ, pow_succ]
    have hr : r = 0 ∨ r = 1 ∨ r = 2 := by revert r; decide
    rcases hr with rfl | rfl | rfl
    · simp only [show (0 : ZMod 3) - 1 = 2 by decide, show (0 : ZMod 3) - 2 = 1 by decide]
      norm_num
      linear_combination h1 + h2
    · simp only [show (1 : ZMod 3) - 1 = 0 by decide, show (1 : ZMod 3) - 2 = 2 by decide]
      norm_num
      linear_combination h0 + h2
    · simp only [show (2 : ZMod 3) - 1 = 1 by decide, show (2 : ZMod 3) - 2 = 0 by decide]
      norm_num [show (2 : ZMod 3) ≠ 0 by decide]
      linear_combination h0 + h1

lemma g0 (L : ℕ) : 3 * g L 0 = 2 ^ L + 2 * (-1 : ℤ) ^ L := by
  simpa using g_closed L 0

lemma g1 (L : ℕ) : 3 * g L 1 = 2 ^ L - (-1 : ℤ) ^ L := by
  have := g_closed L 1
  simp only [show (1 : ZMod 3) ≠ 0 by decide, if_false] at this
  linear_combination this

lemma g2 (L : ℕ) : 3 * g L 2 = 2 ^ L - (-1 : ℤ) ^ L := by
  have := g_closed L 2
  simp only [show (2 : ZMod 3) ≠ 0 by decide, if_false] at this
  linear_combination this

lemma count_eq (t1 t2 t : ℕ) :
    (((Finset.univ : Finset ((Fin t1 → ZMod 3) × (Fin t2 → ZMod 3) × (Fin t → ZMod 3))).filter
      (fun p =>
        (∀ i : Fin t1, p.1 i ≠ 0) ∧
        (∀ j : Fin t2, p.2.1 j ≠ 0) ∧
        (∀ l : Fin t, p.2.2 l ≠ 0) ∧
        (Finset.univ : Finset (Fin t1)).sum p.1 + (Finset.univ : Finset (Fin t)).sum p.2.2 = 0 ∧
        (Finset.univ : Finset (Fin t2)).sum p.2.1 + (Finset.univ : Finset (Fin t)).sum p.2.2 = 0)).card : ℤ)
      = ∑ r : ZMod 3, g t r * (g t1 (-r) * g t2 (-r)) := by
  rw [Finset.natCast_card_filter, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have key : ∀ (p1 : Fin t1 → ZMod 3) (p2 : Fin t2 → ZMod 3) (q : Fin t → ZMod 3),
      (if (∀ i : Fin t1, p1 i ≠ 0) ∧ (∀ j : Fin t2, p2 j ≠ 0) ∧ (∀ l : Fin t, q l ≠ 0) ∧
          (Finset.univ : Finset (Fin t1)).sum p1 + (Finset.univ : Finset (Fin t)).sum q = 0 ∧
          (Finset.univ : Finset (Fin t2)).sum p2 + (Finset.univ : Finset (Fin t)).sum q = 0
        then (1 : ℤ) else 0) =
      (if (∀ l : Fin t, q l ≠ 0) then (1 : ℤ) else 0) *
        ((if (∀ i : Fin t1, p1 i ≠ 0) ∧ (Finset.univ : Finset (Fin t1)).sum p1 =
            -(Finset.univ : Finset (Fin t)).sum q then (1 : ℤ) else 0) *
         (if (∀ j : Fin t2, p2 j ≠ 0) ∧ (Finset.univ : Finset (Fin t2)).sum p2 =
            -(Finset.univ : Finset (Fin t)).sum q then (1 : ℤ) else 0)) := by
    intro p1 p2 q
    simp only [eq_neg_iff_add_eq_zero]
    by_cases a1 : (∀ i : Fin t1, p1 i ≠ 0) <;>
    by_cases a2 : (∀ j : Fin t2, p2 j ≠ 0) <;>
    by_cases a3 : (∀ l : Fin t, q l ≠ 0) <;>
    by_cases b1 : (Finset.univ : Finset (Fin t1)).sum p1 + (Finset.univ : Finset (Fin t)).sum q = 0 <;>
    by_cases b2 : (Finset.univ : Finset (Fin t2)).sum p2 + (Finset.univ : Finset (Fin t)).sum q = 0 <;>
    simp [a1, a2, a3, b1, b2]
  simp_rw [key]
  have inner : ∀ q : Fin t → ZMod 3,
      ∑ p1 : Fin t1 → ZMod 3, ∑ p2 : Fin t2 → ZMod 3,
        (if (∀ l : Fin t, q l ≠ 0) then (1 : ℤ) else 0) *
        ((if (∀ i : Fin t1, p1 i ≠ 0) ∧ (Finset.univ : Finset (Fin t1)).sum p1 =
            -(Finset.univ : Finset (Fin t)).sum q then (1 : ℤ) else 0) *
         (if (∀ j : Fin t2, p2 j ≠ 0) ∧ (Finset.univ : Finset (Fin t2)).sum p2 =
            -(Finset.univ : Finset (Fin t)).sum q then (1 : ℤ) else 0)) =
      ∑ r : ZMod 3, (if (∀ l : Fin t, q l ≠ 0) ∧ (Finset.univ : Finset (Fin t)).sum q = r
        then (1 : ℤ) else 0) * (g t1 (-r) * g t2 (-r)) := by
    intro q
    have e : ∀ r : ZMod 3, (if (∀ l : Fin t, q l ≠ 0) ∧ (Finset.univ : Finset (Fin t)).sum q = r
        then (1 : ℤ) else 0) = (if (∀ l : Fin t, q l ≠ 0) then (1 : ℤ) else 0) *
          (if (Finset.univ : Finset (Fin t)).sum q = r then (1 : ℤ) else 0) := by
      intro r
      by_cases h1 : (∀ l : Fin t, q l ≠ 0) <;>
      by_cases h2 : (Finset.univ : Finset (Fin t)).sum q = r <;> simp [h1, h2]
    simp_rw [e, mul_assoc, ← Finset.mul_sum]
    congr 1
    simp_rw [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    unfold g
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    split_ifs <;> simp
  conv_lhs => arg 2; ext p1; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp_rw [inner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [← Finset.sum_mul]
  rfl

end PEqualNP.Outside.L_lib_18961

theorem PEqualNP.Outside.L_lib_18961 : (∀ (t1 t2 t : ℕ),
  9 *
    (((Finset.univ : Finset ((Fin t1 → ZMod 3) × (Fin t2 → ZMod 3) × (Fin t → ZMod 3))).filter
      (fun p =>
        (∀ i : Fin t1, p.1 i ≠ 0) ∧
        (∀ j : Fin t2, p.2.1 j ≠ 0) ∧
        (∀ l : Fin t, p.2.2 l ≠ 0) ∧
        (Finset.univ : Finset (Fin t1)).sum p.1 + (Finset.univ : Finset (Fin t)).sum p.2.2 = 0 ∧
        (Finset.univ : Finset (Fin t2)).sum p.2.1 + (Finset.univ : Finset (Fin t)).sum p.2.2 = 0)).card : ℤ) =
  (2 : ℤ) ^ (t1 + t2 + t) +
    2 * (2 : ℤ) ^ t2 * (-1 : ℤ) ^ (t1 + t) +
    2 * (2 : ℤ) ^ t1 * (-1 : ℤ) ^ (t2 + t) +
    2 * (2 : ℤ) ^ t * (-1 : ℤ) ^ (t1 + t2) +
    2 * (-1 : ℤ) ^ (t1 + t2 + t)) := by
  intro t1 t2 t
  rw [PEqualNP.Outside.L_lib_18961.count_eq, PEqualNP.Outside.L_lib_18961.sum_three]
  simp only [neg_zero, show -(1 : ZMod 3) = 2 by decide, show -(2 : ZMod 3) = 1 by decide]
  have a0 := PEqualNP.Outside.L_lib_18961.g0 t; have a1 := PEqualNP.Outside.L_lib_18961.g1 t; have a2 := PEqualNP.Outside.L_lib_18961.g2 t
  have b0 := PEqualNP.Outside.L_lib_18961.g0 t1; have b1 := PEqualNP.Outside.L_lib_18961.g1 t1; have b2 := PEqualNP.Outside.L_lib_18961.g2 t1
  have c0 := PEqualNP.Outside.L_lib_18961.g0 t2; have c1 := PEqualNP.Outside.L_lib_18961.g1 t2; have c2 := PEqualNP.Outside.L_lib_18961.g2 t2
  have h27 : (27 : ℤ) * (9 * (PEqualNP.Outside.L_lib_18961.g t 0 * (PEqualNP.Outside.L_lib_18961.g t1 0 * PEqualNP.Outside.L_lib_18961.g t2 0) + PEqualNP.Outside.L_lib_18961.g t 1 * (PEqualNP.Outside.L_lib_18961.g t1 2 * PEqualNP.Outside.L_lib_18961.g t2 2) +
      PEqualNP.Outside.L_lib_18961.g t 2 * (PEqualNP.Outside.L_lib_18961.g t1 1 * PEqualNP.Outside.L_lib_18961.g t2 1))) = 27 * ((2 : ℤ) ^ (t1 + t2 + t) +
    2 * (2 : ℤ) ^ t2 * (-1 : ℤ) ^ (t1 + t) +
    2 * (2 : ℤ) ^ t1 * (-1 : ℤ) ^ (t2 + t) +
    2 * (2 : ℤ) ^ t * (-1 : ℤ) ^ (t1 + t2) +
    2 * (-1 : ℤ) ^ (t1 + t2 + t)) := by
    linear_combination (81 * PEqualNP.Outside.L_lib_18961.g t1 0 * PEqualNP.Outside.L_lib_18961.g t2 0) * a0
      + (27 * (2 ^ t + 2 * (-1 : ℤ) ^ t) * PEqualNP.Outside.L_lib_18961.g t2 0) * b0
      + (9 * (2 ^ t + 2 * (-1 : ℤ) ^ t) * (2 ^ t1 + 2 * (-1 : ℤ) ^ t1)) * c0
      + (81 * PEqualNP.Outside.L_lib_18961.g t1 2 * PEqualNP.Outside.L_lib_18961.g t2 2) * a1
      + (27 * (2 ^ t - (-1 : ℤ) ^ t) * PEqualNP.Outside.L_lib_18961.g t2 2) * b2
      + (9 * (2 ^ t - (-1 : ℤ) ^ t) * (2 ^ t1 - (-1 : ℤ) ^ t1)) * c2
      + (81 * PEqualNP.Outside.L_lib_18961.g t1 1 * PEqualNP.Outside.L_lib_18961.g t2 1) * a2
      + (27 * (2 ^ t - (-1 : ℤ) ^ t) * PEqualNP.Outside.L_lib_18961.g t2 1) * b1
      + (9 * (2 ^ t - (-1 : ℤ) ^ t) * (2 ^ t1 - (-1 : ℤ) ^ t1)) * c1
  linarith

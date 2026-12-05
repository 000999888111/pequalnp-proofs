import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_312_aux

theorem cnt_range (a : ℕ) : ∀ W : ℕ,
    (∑ j ∈ Finset.range W, if a ≤ j then (1 : ℚ) else 0) = (W : ℚ) - (min W a : ℕ) := by
  intro W
  induction W with
  | zero => simp
  | succ W ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h : a ≤ W
    · rw [if_pos h, min_eq_right h, min_eq_right (by omega)]
      push_cast; ring
    · rw [if_neg h, min_eq_left (by omega), min_eq_left (by omega)]
      push_cast; ring

theorem cnt (W left t : ℕ) :
    (∑ j : Fin W, if t ≤ left + j.val then (1 : ℚ) else 0) =
      (W : ℚ) - (min W (t - left) : ℕ) := by
  rw [← cnt_range (t - left) W, ← Fin.sum_univ_eq_sum_range (fun j => if t - left ≤ j then (1 : ℚ) else 0)]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : t ≤ left + j.val
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega)]

end PEqualNP.Outside.L_clb_312_aux

theorem PEqualNP.Outside.L_clb_312 : ∀ (n left width : Nat) (weight : Fin n → ℚ) (yes no : Fin n → Nat),
  0 < width →
  let clip := fun (t : Nat) => min width (t - left)
  let accept := fun (t : Fin n → Nat) =>
    (Finset.univ.sum (fun i => weight i * (Finset.univ.sum (fun j : Fin width =>
      if t i ≤ left + j.val then (1 : ℚ) else 0)))) / (width : ℚ)
  accept yes - accept no =
    (Finset.univ.sum (fun i => weight i * ((clip (no i) : ℚ) - (clip (yes i) : ℚ)))) /
      (width : ℚ) := by
  intro n left width weight yes no _ clip accept
  simp only [accept, clip, PEqualNP.Outside.L_clb_312_aux.cnt]
  rw [← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

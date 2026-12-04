import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_18545 : (let edot : (ℤ × ℤ) → (ℤ × ℤ) → ℤ := fun p q => p.1 * q.1 + 3 * p.2 * q.2;
let u : ℤ × ℤ := (2, 0);
let anti : ℤ × ℤ := (-2, 0);
let val : ℤ × ℤ := (-1, 1);
let half : ℤ × ℤ := (1, 1);
(edot u u = 4 ∧ edot anti anti = 4 ∧ edot val val = 4 ∧ edot half half = 4 ∧
  edot u anti = -4 ∧ edot u val = -2 ∧ edot u half = 2 ∧
  edot u anti + edot u half = edot u val ∧
  3 * edot u anti + edot u u = 4 * edot u val) ∧
(∀ d : ℕ, 4 ≤ d →
  let w : Fin d → ℤ × ℤ := fun i => if i.val = 0 then u else if i.val < 4 then anti else val;
  (∀ i : Fin d, edot (w i) (w i) = 4) ∧
  (∃ i : Fin d, w i = u) ∧
  (Finset.univ : Finset (Fin d)).sum (fun i => edot u (w i)) + 2 * (d : ℤ) = 0)) := by
  intro edot u anti val half
  refine ⟨by simp only [edot, u, anti, val, half]; norm_num, ?_⟩
  intro d hd w
  have key : ∀ n : ℕ, (Finset.range n).sum
      (fun k => edot u (if k = 0 then u else if k < 4 then anti else val))
      = if n = 0 then 0 else if n < 4 then 4 - 4 * ((n : ℤ) - 1) else -2 * (n : ℤ) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [edot, u, anti, val]
      rcases Nat.lt_or_ge m 4 with h | h
      · interval_cases m <;> norm_num
      · have h1 : m ≠ 0 := by omega
        have h2 : ¬ m < 4 := by omega
        have h3 : m + 1 ≠ 0 := by omega
        have h4 : ¬ m + 1 < 4 := by omega
        simp only [h1, h2, h3, h4, ite_false]
        push_cast; ring
  refine ⟨?_, ⟨⟨0, by omega⟩, by simp [w]⟩, ?_⟩
  · intro i
    simp only [w, edot, u, anti, val]
    split_ifs <;> norm_num
  · have hs : (Finset.univ : Finset (Fin d)).sum (fun i => edot u (w i))
        = (Finset.range d).sum
          (fun k => edot u (if k = 0 then u else if k < 4 then anti else val)) := by
      rw [Finset.sum_range (fun k => edot u (if k = 0 then u else if k < 4 then anti else val))]
    rw [hs, key d]
    have h1 : d ≠ 0 := by omega
    have h2 : ¬ d < 4 := by omega
    simp only [h1, h2, ite_false]
    ring

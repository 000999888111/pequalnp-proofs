import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7345

open Finset

theorem pair_id {R : Type} [CommRing R] (h2 : (2 : R) = 0) (a b c : R) :
    (a ^ 2 + a * b + b ^ 2) + (b ^ 2 + b * c + c ^ 2) = (a + c) * (a + b + c) := by
  linear_combination (b ^ 2 - a * c) * h2

theorem tele {R : Type} [CommRing R] (h2 : (2 : R) = 0) (v : ℕ → R) (k : ℕ) :
    (∑ i ∈ range k, (v (2 * i) + v (2 * i + 2))) = v 0 + v (2 * k) := by
  induction k with
  | zero => simp only [sum_range_zero, mul_zero]; linear_combination (-(v 0)) * h2
  | succ n ih =>
    rw [sum_range_succ, ih, show 2 * (n + 1) = 2 * n + 2 by ring]
    linear_combination v (2 * n) * h2

theorem tele_fin {R : Type} [CommRing R] (h2 : (2 : R) = 0) (v : ℕ → R) (k : ℕ) :
    (∑ i : Fin k, (v (2 * i.val) + v (2 * i.val + 2))) = v 0 + v (2 * k) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => v (2 * i) + v (2 * i + 2)) k]
  exact tele h2 v k

theorem prod_split {R : Type} [CommRing R] (k : ℕ) (s : Fin k → R) (i : Fin k) :
    s i * (univ.filter (fun j : Fin k => j ≠ i)).prod (fun j => s j) = univ.prod (fun j => s j) := by
  rw [filter_ne']
  exact mul_prod_erase univ s (mem_univ i)

end PEqualNP.Outside.L_lib_7345

open PEqualNP.Outside.L_lib_7345 in
theorem PEqualNP.Outside.L_lib_7345 : ∀ {R : Type} [CommRing R], (2 : R) = 0 → ∀ (k : ℕ) (v : ℕ → R), let e : R → R → R := fun a b => a ^ 2 + a * b + b ^ 2; let s : Fin k → R := fun i => v (2 * i.val) + v (2 * i.val + 1) + v (2 * i.val + 2); let P : R := Finset.univ.prod (fun j : Fin k => s j); let S : R := Finset.univ.sum (fun i : Fin k => (e (v (2 * i.val)) (v (2 * i.val + 1)) + e (v (2 * i.val + 1)) (v (2 * i.val + 2))) * (Finset.univ.filter (fun j : Fin k => j ≠ i)).prod (fun j => s j)); (S = (v 0 + v (2 * k)) * P) ∧ (v (2 * k) = v 0 → S = 0) ∧ (P = (v 0 * v (2 * k)) * S + (v (2 * k) * e (v 0) (v (2 * k)) + (v (2 * k) ^ 3 + 1)) * P) := by
  intro R _ h2 k v e s P S
  have h1 : S = (v 0 + v (2 * k)) * P := by
    have hterm : ∀ i : Fin k, (e (v (2 * i.val)) (v (2 * i.val + 1)) + e (v (2 * i.val + 1)) (v (2 * i.val + 2))) * (Finset.univ.filter (fun j : Fin k => j ≠ i)).prod (fun j => s j) = (v (2 * i.val) + v (2 * i.val + 2)) * P := by
      intro i
      have hp := prod_split k s i
      simp only [e]
      rw [pair_id h2]
      have hs : s i = v (2 * i.val) + v (2 * i.val + 1) + v (2 * i.val + 2) := rfl
      rw [show P = Finset.univ.prod (fun j => s j) from rfl, ← hp, hs]
      ring
    show (∑ i : Fin k, _) = _
    rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.sum_mul, tele_fin h2 v k]
  refine ⟨h1, fun h => ?_, ?_⟩
  · rw [h1, h]
    linear_combination (v 0 * P) * h2
  · simp only [e]
    linear_combination (-(v 0 * v (2 * k))) * h1 - P * (v 0 ^ 2 * v (2 * k) + v 0 * v (2 * k) ^ 2 + v (2 * k) ^ 3) * h2

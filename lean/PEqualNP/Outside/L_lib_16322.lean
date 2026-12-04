import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SimpRw

open scoped BigOperators

theorem PEqualNP.Outside.L_lib_16322 : (let u1 : ZMod 3 → ℤ := fun a => if a = 0 then 2 else -1;
let u2 : ZMod 3 → ℤ := fun a => if a = 0 then 0 else if a = 1 then 1 else -1;
(∀ (n k : ℕ) (adj : Fin n → Fin n → Bool) (c : Fin n → ZMod 3),
  (∀ v w : Fin n, adj v w = true → c v ≠ c w) →
  (∀ (v : Fin n) (a : ZMod 3), a ≠ c v →
    (Finset.univ.filter (fun w : Fin n => adj v w = true ∧ c w = a)).card = k) →
  ∀ v : Fin n,
    (Finset.univ.filter (fun w : Fin n => adj v w = true)).sum (fun w =>
      (Finset.univ.filter (fun z : Fin n => adj w z = true)).sum (fun z => u1 (c z))) -
      (2 * k : ℤ) * u1 (c v) = ((k : ℤ) * (k : ℤ) - 2 * (k : ℤ)) * u1 (c v) ∧
    (Finset.univ.filter (fun w : Fin n => adj v w = true)).sum (fun w =>
      (Finset.univ.filter (fun z : Fin n => adj w z = true)).sum (fun z => u2 (c z))) -
      (2 * k : ℤ) * u2 (c v) = ((k : ℤ) * (k : ℤ) - 2 * (k : ℤ)) * u2 (c v)) ∧
(∀ k : ℕ, (k * k < 4 * (2 * k - 1) ↔ (1 ≤ k ∧ k ≤ 7)) ∧ (8 ≤ k → 4 * (2 * k - 1) < k * k)) ∧
(∀ (k : ℕ) (r : ℤ), 1 ≤ k → k ≤ 7 → 1 ≤ r * r - r * (k : ℤ) + 2 * (k : ℤ) - 1) ∧
((4 : ℤ) * 4 - 4 * 8 + 2 * 8 - 1 = -1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n k adj c hproper hcount v
    let N (x : Fin n) := Finset.univ.filter (fun w : Fin n => adj x w = true)
    have fiber (x : Fin n) (a : ZMod 3) :
        ((N x).filter (fun w => c w = a)).card = (if a = c x then 0 else k) := by
      by_cases h : a = c x
      · subst a
        have he : (N x).filter (fun w => c w = c x) = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro w hw
          obtain ⟨hN, hc⟩ := Finset.mem_filter.mp hw
          exact hproper x w (Finset.mem_filter.mp hN).2 hc.symm
        simp [he]
      · rw [ite_eq_right h, ← hcount x a h]
        congr 1
        ext w
        simp [N]
    have hone (f : ZMod 3 → ℤ)
        (hf : ∀ b : ZMod 3, (∑ a : ZMod 3, if a = b then 0 else f a) = -f b)
        (x : Fin n) : (∑ w ∈ N x, f (c w)) = -(k : ℤ) * f (c x) := by
      calc
        _ = ∑ a : ZMod 3, ∑ _w ∈ (N x).filter (fun w => c w = a), f a :=
          (Finset.sum_fiberwise_of_maps_to' (s := N x) (t := Finset.univ) (g := c)
            (fun w _ => Finset.mem_univ (c w)) f).symm
        _ = ∑ a : ZMod 3, (k : ℤ) * (if a = c x then 0 else f a) := by
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.sum_const, nsmul_eq_mul, fiber]
          by_cases h : a = c x <;> simp [h]
        _ = -(k : ℤ) * f (c x) := by rw [← Finset.mul_sum, hf]; ring
    have twice (f : ZMod 3 → ℤ)
        (hf : ∀ b : ZMod 3, (∑ a : ZMod 3, if a = b then 0 else f a) = -f b) :
        (∑ w ∈ N v, ∑ z ∈ N w, f (c z)) - (2 * k : ℤ) * f (c v) =
          ((k : ℤ) * (k : ℤ) - 2 * (k : ℤ)) * f (c v) := by
      simp_rw [hone f hf]
      rw [← Finset.mul_sum, hone f hf]
      ring
    exact ⟨twice (fun a => if a = 0 then 2 else -1) (by decide),
      twice (fun a => if a = 0 then 0 else if a = 1 then 1 else -1) (by decide)⟩
  · intro k
    have large (hk : 8 ≤ k) : 4 * (2 * k - 1) < k * k := by
      have hmul := Nat.mul_le_mul_right k hk
      omega
    refine ⟨⟨?_, ?_⟩, large⟩
    · intro h
      have hk : k < 8 := by
        by_contra! h8
        exact (Nat.lt_asymm h) (large h8)
      have hpos : k ≠ 0 := by
        rintro rfl
        norm_num at h
      omega
    · rintro ⟨hl, hu⟩
      interval_cases k <;> decide
  · intro k r hl hu
    have hlo : (1 : ℤ) ≤ k := by exact_mod_cast hl
    have hhi : (k : ℤ) ≤ 7 := by exact_mod_cast hu
    by_contra! h
    have hzero : r * r - r * (k : ℤ) + 2 * (k : ℤ) - 1 ≤ 0 := by omega
    nlinarith [sq_nonneg (2 * r - (k : ℤ)), mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)]
  · norm_num

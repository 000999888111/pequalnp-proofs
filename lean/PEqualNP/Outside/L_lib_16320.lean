import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16320_aux

open scoped BigOperators

def first (a : ZMod 3) : ℤ := if a = 0 then 2 else -1
def second (a : ZMod 3) : ℤ := if a = 0 then 0 else if a = 1 then 1 else -1

theorem first_zero : ∑ a : ZMod 3, first a = 0 := by decide +kernel
theorem second_zero : ∑ a : ZMod 3, second a = 0 := by decide +kernel

theorem neighbor_sum {n k : ℕ} (adj : Fin n → Fin n → Bool) (c : Fin n → ZMod 3)
    (proper : ∀ v w, adj v w = true → c v ≠ c w)
    (count : ∀ v a, a ≠ c v →
      (Finset.univ.filter fun w => adj v w = true ∧ c w = a).card = k)
    (v : Fin n) (f : ZMod 3 → ℤ) :
    (∑ w ∈ Finset.univ.filter (fun w => adj v w = true), f (c w)) =
      (k : ℤ) * ∑ a ∈ Finset.univ.erase (c v), f a := by
  classical
  let s : Finset (Fin n) := Finset.univ.filter fun w => adj v w = true
  have card_fiber (a : ZMod 3) :
      (s.filter (fun w => c w = a)).card = if a ≠ c v then k else 0 := by
    by_cases ha : a = c v
    · subst a
      have hempty : s.filter (fun w => c w = c v) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro w hw
        have h := Finset.mem_filter.mp hw
        exact (proper v w (Finset.mem_filter.mp h.1).2) h.2.symm
      simp [hempty]
    · rw [ite_eq_left ha, show s.filter (fun w => c w = a) =
          Finset.univ.filter (fun w => adj v w = true ∧ c w = a) from Finset.filter_filter ..]
      exact count v a ha
  change ∑ w ∈ s, f (c w) = _
  have erase_eq : (Finset.univ.filter (fun a : ZMod 3 => a ≠ c v)) =
      Finset.univ.erase (c v) := by
    ext a
    simp
  rw [← Finset.sum_fiberwise' s c f, Finset.mul_sum, ← erase_eq, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Finset.sum_const, nsmul_eq_mul, card_fiber]
  by_cases ha : a ≠ c v <;> simp [ha]

theorem omit_sum (f : ZMod 3 → ℤ) (zero : ∑ a, f a = 0) (a : ZMod 3) :
    ∑ x ∈ Finset.univ.erase a, f x = -f a := by
  have h := Finset.sum_erase_add Finset.univ f (Finset.mem_univ a)
  rw [zero] at h
  omega

end PEqualNP.Outside.L_lib_16320_aux

open scoped BigOperators
open PEqualNP.Outside.L_lib_16320_aux

theorem PEqualNP.Outside.L_lib_16320 : (let u1 : ZMod 3 → ℤ := fun a => if a = 0 then 2 else -1;
let u2 : ZMod 3 → ℤ := fun a => if a = 0 then 0 else if a = 1 then 1 else -1;
∀ (n k : ℕ) (adj : Fin n → Fin n → Bool) (c : Fin n → ZMod 3),
  (∀ v w : Fin n, adj v w = true → c v ≠ c w) →
  (∀ (v : Fin n) (a : ZMod 3), a ≠ c v →
    (Finset.univ.filter (fun w : Fin n => adj v w = true ∧ c w = a)).card = k) →
  (∀ v : Fin n, (Finset.univ.filter (fun w : Fin n => adj v w = true)).card = 2 * k) ∧
  (∀ v : Fin n,
    (Finset.univ.filter (fun w : Fin n => adj v w = true)).sum (fun w => u1 (c w)) = -(k : ℤ) * u1 (c v) ∧
    (Finset.univ.filter (fun w : Fin n => adj v w = true)).sum (fun w => u2 (c w)) = -(k : ℤ) * u2 (c v)) ∧
  (∀ (r : ℤ) (v : Fin n),
    (r * r - 1 + (2 * k : ℤ)) * u1 (c v) +
      r * (Finset.univ.filter (fun w : Fin n => adj v w = true)).sum (fun w => u1 (c w)) =
      (r * r - r * (k : ℤ) + 2 * (k : ℤ) - 1) * u1 (c v) ∧
    (r * r - 1 + (2 * k : ℤ)) * u2 (c v) +
      r * (Finset.univ.filter (fun w : Fin n => adj v w = true)).sum (fun w => u2 (c w)) =
      (r * r - r * (k : ℤ) + 2 * (k : ℤ) - 1) * u2 (c v))) := by
  dsimp only
  intro n k adj c proper count
  have sumFirst (v : Fin n) :
      (∑ w ∈ Finset.univ.filter (fun w => adj v w = true), first (c w)) =
        -(k : ℤ) * first (c v) := by
    rw [neighbor_sum adj c proper count v first, omit_sum first first_zero]
    ring
  have sumSecond (v : Fin n) :
      (∑ w ∈ Finset.univ.filter (fun w => adj v w = true), second (c w)) =
        -(k : ℤ) * second (c v) := by
    rw [neighbor_sum adj c proper count v second, omit_sum second second_zero]
    ring
  refine ⟨?_, fun v => ⟨sumFirst v, sumSecond v⟩, ?_⟩
  · intro v
    have hv := neighbor_sum adj c proper count v (fun _ => (1 : ℤ))
    simp [Finset.sum_const, Finset.card_erase_of_mem, ZMod.card] at hv
    omega
  · intro r v
    change ((r*r-1+(2*k : ℤ))*first (c v) +
        r*(∑ w ∈ Finset.univ.filter (fun w => adj v w = true), first (c w)) =
          (r*r-r*(k : ℤ)+2*(k : ℤ)-1)*first (c v)) ∧
      ((r*r-1+(2*k : ℤ))*second (c v) +
        r*(∑ w ∈ Finset.univ.filter (fun w => adj v w = true), second (c w)) =
          (r*r-r*(k : ℤ)+2*(k : ℤ)-1)*second (c v))
    constructor
    · rw [sumFirst]; ring
    · rw [sumSecond]; ring

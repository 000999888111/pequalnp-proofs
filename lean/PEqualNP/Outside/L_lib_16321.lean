import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16321 : (let u1 : ZMod 3 → ℤ := fun a => if a = 0 then 2 else -1;
let u2 : ZMod 3 → ℤ := fun a => if a = 0 then 0 else if a = 1 then 1 else -1;
let dotE : ZMod 3 → ZMod 3 → ℤ := fun a b => u1 a * u1 b + 3 * u2 a * u2 b;
∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (c : Fin n → ZMod 3),
  (∀ u v : Fin n, adj u v = true → c u ≠ c v) →
  let Edir : ℕ := (Finset.univ.filter (fun p : Fin n × Fin n => adj p.1 p.2 = true)).card;
  let QA : ℤ := (Finset.univ.filter (fun p : Fin n × Fin n => adj p.1 p.2 = true)).sum
    (fun p => dotE (c p.1) (c p.2));
  let QL : ℤ := (Finset.univ.filter (fun p : Fin n × Fin n => adj p.1 p.2 = true)).sum
    (fun p => dotE (c p.1) (c p.1) - dotE (c p.1) (c p.2));
  QA = -2 * (Edir : ℤ) ∧
  QL = 6 * (Edir : ℤ) ∧
  (∀ r : ℤ, (r * r - 1) * (4 * (n : ℤ)) + 4 * (Edir : ℤ) + r * QA =
    4 * (r * r - 1) * (n : ℤ) + (4 - 2 * r) * (Edir : ℤ)) ∧
  ((2 * 2 - 1) * (4 * (n : ℤ)) + 4 * (Edir : ℤ) + 2 * QA = 12 * (n : ℤ))) := by
  intro u1 u2 dotE n adj c hc Edir QA QL
  have d1 : ∀ a b : ZMod 3, a ≠ b → dotE a b = -2 := by
    simp only [dotE, u1, u2]
    decide
  have d2 : ∀ a : ZMod 3, dotE a a = 4 := by
    simp only [dotE, u1, u2]
    decide
  have hA : QA = -2 * (Edir : ℤ) := by
    have : QA = (Finset.univ.filter (fun p : Fin n × Fin n => adj p.1 p.2 = true)).sum (fun _ => (-2 : ℤ)) :=
      Finset.sum_congr rfl fun p hp => d1 _ _ (hc p.1 p.2 (Finset.mem_filter.mp hp).2)
    rw [this, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hL : QL = 6 * (Edir : ℤ) := by
    have : QL = (Finset.univ.filter (fun p : Fin n × Fin n => adj p.1 p.2 = true)).sum (fun _ => (6 : ℤ)) :=
      Finset.sum_congr rfl fun p hp => by
        rw [d2, d1 _ _ (hc p.1 p.2 (Finset.mem_filter.mp hp).2)]
        norm_num
    rw [this, Finset.sum_const, nsmul_eq_mul, mul_comm]
  refine ⟨hA, hL, fun r => ?_, ?_⟩
  · rw [hA]
    ring
  · rw [hA]
    ring

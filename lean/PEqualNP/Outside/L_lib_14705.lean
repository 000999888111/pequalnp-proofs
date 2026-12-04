import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_14705 : (∀ (n : ℕ) (c : Fin n → ZMod 3) (u v z : Fin n),
  (∀ s1 s2 : ZMod 3, s1 ≠ s2 → c v - c u ≠ s1 → c v - c u ≠ s2 →
    c v - c u = -(s1 + s2) ∧ c v = c u - (s1 + s2)) ∧
  (∀ s1 s2 s3 : ZMod 3, s1 ≠ s2 → s2 ≠ s3 → s1 ≠ s3 →
    c v - c u ≠ s1 → c v - c u ≠ s2 → c v - c u ≠ s3 → False) ∧
  (∀ delta s : ZMod 3, c v = c u + delta →
    (c z - c v ≠ s ↔ c z - c u ≠ s + delta))) := by
  intro n c u v z
  have k1 : ∀ a b s1 s2 : ZMod 3, s1 ≠ s2 → b - a ≠ s1 → b - a ≠ s2 → b - a = -(s1 + s2) ∧ b = a - (s1 + s2) := by decide
  have k2 : ∀ d s1 s2 s3 : ZMod 3, s1 ≠ s2 → s2 ≠ s3 → s1 ≠ s3 → (d = s1 ∨ d = s2 ∨ d = s3) := by decide
  refine ⟨fun s1 s2 => k1 (c u) (c v) s1 s2, fun s1 s2 s3 a1 a2 a3 b1 b2 b3 => (k2 (c v - c u) s1 s2 s3 a1 a2 a3).elim b1 (fun h => h.elim b2 b3), ?_⟩
  intro delta s h
  rw [h, not_iff_not]
  constructor
  · intro e
    rw [← e]
    ring
  · intro e
    rw [← sub_sub, e]
    ring

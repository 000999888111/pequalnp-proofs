import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_124

theorem bern (p i : ℕ) : i * p ^ i ≤ p * (p + 1) ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h : p ^ i ≤ (p + 1) ^ i := Nat.pow_le_pow_left (Nat.le_succ p) i
    calc (i + 1) * p ^ (i + 1) = p * (i * p ^ i) + p * p ^ i := by ring
      _ ≤ p * (p * (p + 1) ^ i) + p * (p + 1) ^ i :=
        Nat.add_le_add (Nat.mul_le_mul_left _ ih) (Nat.mul_le_mul_left _ h)
      _ = p * (p + 1) ^ (i + 1) := by ring

theorem main (p q : ℕ) (hpq : p < q) (k : ℕ) : ∃ i : ℕ, 2 * k * p ^ i ≤ q ^ i := by
  rcases Nat.eq_zero_or_pos p with h | h
  · subst h
    exact ⟨1, by simp⟩
  · refine ⟨2 * k * p, ?_⟩
    have h1 := bern p (2 * k * p)
    have h2 : (p + 1) ^ (2 * k * p) ≤ q ^ (2 * k * p) := Nat.pow_le_pow_left hpq _
    have h3 : p * (2 * k * p ^ (2 * k * p)) ≤ p * (p + 1) ^ (2 * k * p) := by
      calc p * (2 * k * p ^ (2 * k * p)) = 2 * k * p * p ^ (2 * k * p) := by ring
        _ ≤ p * (p + 1) ^ (2 * k * p) := h1
    exact le_trans (Nat.le_of_mul_le_mul_left h3 h) h2

end PEqualNP.Outside.L_lib_124

theorem PEqualNP.Outside.L_lib_124 : ∀ p' q : ℕ, p' < q → ∀ k : ℕ, ∃ i : ℕ, 2 * k * p' ^ i ≤ q ^ i :=
  fun p q hpq k => PEqualNP.Outside.L_lib_124.main p q hpq k

import Mathlib

/-!
# L-lib-3473: for `s ≤ k ≤ n`, `n ^ s * choose k s ≤ k ^ s * choose n s`

A known inequality, rebuilt. Proof: the same inequality for descending factorials by induction
on `s` (each factor `n * (k - s) ≤ k * (n - s)` since `k ≤ n`), then
`descFactorial n s = s ! * choose n s` and cancelling `s !`.
-/

namespace PEqualNP.Library.Floor3473

theorem factor_le (n k s : ℕ) (h : k ≤ n) : n * (k - s) ≤ k * (n - s) := by
  have h1 : k * s ≤ n * s := Nat.mul_le_mul_right s h
  rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_comm k n]
  omega

theorem desc_le (n k : ℕ) (h : k ≤ n) :
    ∀ s : ℕ, n ^ s * k.descFactorial s ≤ k ^ s * n.descFactorial s := by
  intro s
  induction s with
  | zero => simp
  | succ s ih =>
    have hf := factor_le n k s h
    have hm := Nat.mul_le_mul hf ih
    calc n ^ (s + 1) * k.descFactorial (s + 1)
        = n * (k - s) * (n ^ s * k.descFactorial s) := by
          rw [Nat.descFactorial_succ, pow_succ]; ring
      _ ≤ k * (n - s) * (k ^ s * n.descFactorial s) := hm
      _ = k ^ (s + 1) * n.descFactorial (s + 1) := by
          rw [Nat.descFactorial_succ, pow_succ]; ring

end PEqualNP.Library.Floor3473

open PEqualNP.Library.Floor3473 in
theorem PEqualNP.Library.L3473 : ∀ (n k s : ℕ), k ≤ n → s ≤ k → n ^ s * k.choose s ≤ k ^ s * n.choose s := by
  intro n k s hkn _
  have h := desc_le n k hkn s
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at h
  have h2 : s.factorial * (n ^ s * k.choose s) ≤ s.factorial * (k ^ s * n.choose s) := by
    calc s.factorial * (n ^ s * k.choose s) = n ^ s * (s.factorial * k.choose s) := by ring
      _ ≤ k ^ s * (s.factorial * n.choose s) := h
      _ = s.factorial * (k ^ s * n.choose s) := by ring
  exact Nat.le_of_mul_le_mul_left h2 (Nat.factorial_pos s)

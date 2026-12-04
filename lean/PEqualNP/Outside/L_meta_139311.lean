import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_139311 : (
  ∀ a d c : ℕ, ∃ c' v₁ : ℕ, ∀ v s : ℕ, v₁ ≤ v → s ≤ v ^ c →
    a * (s + v * (v - 1) / 2 + 1) ^ d + 2 ≤ v ^ c'
  ) := by
  intro a d c
  refine ⟨(c + 2) * d + 1, a * 3 ^ d + 2, ?_⟩
  intro v s hv hs
  have hv1 : 1 ≤ v := by omega
  have hpos : 1 ≤ v ^ ((c + 2) * d) := Nat.one_le_pow _ _ hv1
  have h1 : s ≤ v ^ (c + 2) := le_trans hs (Nat.pow_le_pow_right hv1 (by omega))
  have h2 : v * (v - 1) / 2 ≤ v ^ (c + 2) := by
    calc v * (v - 1) / 2 ≤ v * (v - 1) := Nat.div_le_self _ _
      _ ≤ v * v := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = v ^ 2 := (sq v).symm
      _ ≤ v ^ (c + 2) := Nat.pow_le_pow_right hv1 (by omega)
  have h3 : 1 ≤ v ^ (c + 2) := Nat.one_le_pow _ _ hv1
  have hbase : s + v * (v - 1) / 2 + 1 ≤ 3 * v ^ (c + 2) := by omega
  have hpow : (s + v * (v - 1) / 2 + 1) ^ d ≤ 3 ^ d * v ^ ((c + 2) * d) := by
    calc (s + v * (v - 1) / 2 + 1) ^ d ≤ (3 * v ^ (c + 2)) ^ d := Nat.pow_le_pow_left hbase d
      _ = 3 ^ d * v ^ ((c + 2) * d) := by rw [mul_pow, ← pow_mul]
  have key : a * (s + v * (v - 1) / 2 + 1) ^ d + 2 ≤ (a * 3 ^ d + 2) * v ^ ((c + 2) * d) := by
    have e1 := Nat.mul_le_mul_left a hpow
    have e2 := Nat.mul_le_mul_left 2 hpos
    calc a * (s + v * (v - 1) / 2 + 1) ^ d + 2 ≤ a * (3 ^ d * v ^ ((c + 2) * d)) + 2 * v ^ ((c + 2) * d) := by
          omega
      _ = (a * 3 ^ d + 2) * v ^ ((c + 2) * d) := by ring
  calc a * (s + v * (v - 1) / 2 + 1) ^ d + 2 ≤ (a * 3 ^ d + 2) * v ^ ((c + 2) * d) := key
    _ ≤ v * v ^ ((c + 2) * d) := Nat.mul_le_mul_right _ hv
    _ = v ^ ((c + 2) * d + 1) := by ring

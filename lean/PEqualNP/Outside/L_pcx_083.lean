import Mathlib.Tactic.NormNum

namespace PEqualNP.Outside.L_pcx_083

private lemma power_bound {a b m k : ℕ}
    (base : a * 4 ^ m ≤ b * 5 ^ m) (hk : m ≤ k) :
    a * 4 ^ k ≤ b * 5 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => exact base
  | succ k hk ih =>
      simpa only [pow_succ, ← Nat.mul_assoc] using
        Nat.mul_le_mul ih (by decide : 4 ≤ 5)

end PEqualNP.Outside.L_pcx_083

theorem PEqualNP.Outside.L_pcx_083 : (∀ k : ℕ, 7 ≤ k → 4 * 4 ^ k ≤ 5 ^ k) ∧ (∀ k : ℕ, 3 ≤ k → 16 * 4 ^ k ≤ 9 * 5 ^ k) := by
  constructor
  · intro k hk
    have base : 4 * 4 ^ (7 : ℕ) ≤ 1 * 5 ^ (7 : ℕ) := by norm_num
    simpa only [one_mul] using PEqualNP.Outside.L_pcx_083.power_bound base hk
  · intro k hk
    have base : 16 * 4 ^ (3 : ℕ) ≤ 9 * 5 ^ (3 : ℕ) := by norm_num
    exact PEqualNP.Outside.L_pcx_083.power_bound base hk

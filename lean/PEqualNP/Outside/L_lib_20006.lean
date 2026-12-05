import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_20006 : (∀ D a b c : ℤ, 0 < D → 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c = D →
  let w : ℤ → ℤ := fun x => 3 * D - x;
  w a + w b + w c = 8 * D ∧
  (a < b ↔ w b < w a) ∧
  (a = b ∧ b = c → w a = w b ∧ w b = w c ∧ 3 * w a = 8 * D) ∧
  2 * w a ≤ 3 * w b ∧
  (2 * w a = 3 * w b ↔ a = 0 ∧ b = D)) := by
  intro D a b c hD ha hb hc hsum
  dsimp only
  omega

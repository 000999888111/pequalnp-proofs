import Mathlib.Tactic.Linarith
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_19971 : (∀ D a b c : ℤ, 0 < D → 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c = D →
  let w : ℤ → ℤ := fun x => D + 3 * x;
  w a + w b + w c = 6 * D ∧
  (a < b ↔ w a < w b) ∧
  (b < a → b * w a < a * w b) ∧
  (a = b ∧ b = c → w a = 2 * D ∧ w b = 2 * D ∧ w c = 2 * D) ∧
  w a ≤ 4 * w b ∧
  (w a = 4 * w b ↔ a = D ∧ b = 0)) := by
  intro D a b c hD ha hb hc hsum
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · constructor <;> omega
  · intro h
    nlinarith [mul_pos hD (sub_pos.mpr h)]
  · intro h
    obtain ⟨hab, hbc⟩ := h
    omega
  · omega
  · constructor
    · intro h
      omega
    · intro h
      obtain ⟨rfl, rfl⟩ := h
      omega
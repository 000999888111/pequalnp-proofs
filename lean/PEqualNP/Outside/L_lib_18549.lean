import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_18549 : ((∀ T a : ℤ, 0 < T → 0 ≤ a →
  (T * a < a * a ↔ T < a) ∧
  (a * a < T * a ↔ 0 < a ∧ a < T) ∧
  (T < a → T * (a - T) < a * a - T * T)) ∧
(4286 < 4700 ∧ 4700 < 4861 ∧ 4286 * 4286 < 4700 * 4286 ∧ 4700 * 4861 < 4861 * 4861)) := by
  refine ⟨?_, by norm_num⟩
  intro T a hT ha
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro h
    by_contra hc
    rw [not_lt] at hc
    nlinarith
  · intro h
    have ha' : 0 < a := by linarith
    nlinarith [mul_pos (sub_pos.mpr h) ha']
  · intro h
    constructor
    · by_contra hc
      rw [not_lt] at hc
      have h0 : a = 0 := le_antisymm hc ha
      subst h0
      simp at h
    · by_contra hc
      rw [not_lt] at hc
      nlinarith
  · rintro ⟨h1, h2⟩
    nlinarith [mul_pos (sub_pos.mpr h2) h1]
  · intro h
    have ha' : 0 < a := by linarith
    nlinarith [mul_pos ha' (sub_pos.mpr h)]

import Mathlib.Tactic.Ring
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_18554 : ((∀ s g a1 a2 : ℤ,
  (a2 * a2 + g * g) * ((a1 - s) * (a1 - s) + g * g) - (a1 * a1 + g * g) * ((a2 - s) * (a2 - s) + g * g) =
  s * (a2 - a1) * (2 * g * g + s * (a1 + a2) - 2 * a1 * a2)) ∧
(∀ s g d : ℤ, 0 < s → 0 < g → 0 < d → s * d < 2 * g * g →
  (s * s + g * g) * (d * d + g * g) < ((s + d) * (s + d) + g * g) * (g * g)) ∧
(∀ s g aStar a : ℤ, 0 < s → s < 2 * aStar → aStar * aStar - s * aStar = g * g →
  (aStar * aStar + g * g) * ((a - s) * (a - s) + g * g) - (a * a + g * g) * ((aStar - s) * (aStar - s) + g * g) =
    s * (2 * aStar - s) * (aStar - a) * (aStar - a) ∧
  (a * a + g * g) * ((aStar - s) * (aStar - s) + g * g) ≤ (aStar * aStar + g * g) * ((a - s) * (a - s) + g * g) ∧
  ((a * a + g * g) * ((aStar - s) * (aStar - s) + g * g) = (aStar * aStar + g * g) * ((a - s) * (a - s) + g * g) ↔ a = aStar)) ∧
((3 : ℤ) < 4 ∧ (4 : ℤ) * 4 - 3 * 4 = 2 * 2 ∧ ((3 : ℤ) * 3 + 2 * 2) * ((4 - 3) * (4 - 3) + 2 * 2) < (4 * 4 + 2 * 2) * ((3 - 3) * (3 - 3) + 2 * 2))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s g a1 a2
    ring
  · intro s g d hs _ hd hsd
    have hdiff : ((s + d) * (s + d) + g * g) * (g * g) - (s * s + g * g) * (d * d + g * g) =
        s * d * (2 * g * g - s * d) := by
      ring
    have hpos : 0 < s * d * (2 * g * g - s * d) :=
      mul_pos (mul_pos hs hd) (by omega)
    omega
  · intro s g aStar a hs h2a hg
    have hg' : g * g = aStar * aStar - s * aStar := hg.symm
    have hdiff : (aStar * aStar + g * g) * ((a - s) * (a - s) + g * g) -
        (a * a + g * g) * ((aStar - s) * (aStar - s) + g * g) =
        s * (2 * aStar - s) * (aStar - a) * (aStar - a) := by
      rw [hg']
      ring
    have hcoeff : 0 < s * (2 * aStar - s) := mul_pos hs (by omega)
    have hsq : 0 ≤ (aStar - a) * (aStar - a) := mul_self_nonneg (aStar - a)
    have hnonneg : 0 ≤ s * (2 * aStar - s) * (aStar - a) * (aStar - a) := by
      rw [mul_assoc]
      exact mul_nonneg (le_of_lt hcoeff) hsq
    refine ⟨hdiff, by omega, ?_⟩
    constructor
    · intro heq
      have hzero : s * (2 * aStar - s) * ((aStar - a) * (aStar - a)) = 0 := by
        rw [← mul_assoc]
        omega
      rcases mul_eq_zero.mp hzero with hc | hq
      · exact absurd hc (ne_of_gt hcoeff)
      · rcases mul_eq_zero.mp hq with h0 | h0 <;> omega
    · intro ha
      subst ha
      rfl
  · decide

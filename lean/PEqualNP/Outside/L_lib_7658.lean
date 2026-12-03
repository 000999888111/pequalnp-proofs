import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7658

lemma conv_aux (k : ℕ) (x : ℚ) (hx : 0 ≤ x) (h3 : 3 * x ≤ 1) :
    0 ≤ (1 - x) ^ k - 2 * (1 - 2 * x) ^ k + (1 - 3 * x) ^ k := by
  have ha : (1 - x) ∈ Set.Ici (0 : ℚ) := by
    simp only [Set.mem_Ici]; linarith
  have hb : (1 - 3 * x) ∈ Set.Ici (0 : ℚ) := by
    simp only [Set.mem_Ici]; linarith
  have h := (convexOn_pow k).2 ha hb (by norm_num : (0 : ℚ) ≤ 1 / 2)
    (by norm_num : (0 : ℚ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℚ) + 1 / 2 = 1)
  simp only [smul_eq_mul] at h
  have he : (1 / 2 : ℚ) * (1 - x) + 1 / 2 * (1 - 3 * x) = 1 - 2 * x := by ring
  rw [he] at h
  linarith

end PEqualNP.Outside.L_lib_7658

theorem PEqualNP.Outside.L_lib_7658 : (let Wc : ℕ → ℚ → ℚ := fun k x => (1 - x) ^ k - 2 * (1 - 2 * x) ^ k + (1 - 3 * x) ^ k;
let Z : ℕ → ℚ → ℚ := fun k x => 3 * (1 - x) ^ k - 3 * (1 - 2 * x) ^ k + (1 - 3 * x) ^ k;
(∀ (k : ℕ) (x : ℚ), 0 ≤ x → 3 * x ≤ 1 → 0 ≤ Wc k x) ∧
(∀ x : ℚ, 0 < x → 3 * x ≤ 1 → Wc 2 x < x * Z 2 x) ∧
(∀ x : ℚ, 0 < x → 3 * x ≤ 1 → Wc 3 x < x * Z 3 x) ∧
((1 / 4 : ℚ) * Z 4 (1 / 4) < Wc 4 (1 / 4)) ∧
(Wc 4 (1 / 3) < (1 / 3 : ℚ) * Z 4 (1 / 3))) := by
  intro Wc Z
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k x hx h3
    exact PEqualNP.Outside.L_lib_7658.conv_aux k x hx h3
  · intro x hx h3
    show (1 - x) ^ 2 - 2 * (1 - 2 * x) ^ 2 + (1 - 3 * x) ^ 2
      < x * (3 * (1 - x) ^ 2 - 3 * (1 - 2 * x) ^ 2 + (1 - 3 * x) ^ 2)
    have he : (1 - x) ^ 2 - 2 * (1 - 2 * x) ^ 2 + (1 - 3 * x) ^ 2
        - x * (3 * (1 - x) ^ 2 - 3 * (1 - 2 * x) ^ 2 + (1 - 3 * x) ^ 2)
        = -(x * (1 - 2 * x)) := by ring
    have hp : 0 < x * (1 - 2 * x) := mul_pos hx (by linarith)
    linarith
  · intro x hx h3
    show (1 - x) ^ 3 - 2 * (1 - 2 * x) ^ 3 + (1 - 3 * x) ^ 3
      < x * (3 * (1 - x) ^ 3 - 3 * (1 - 2 * x) ^ 3 + (1 - 3 * x) ^ 3)
    have he : (1 - x) ^ 3 - 2 * (1 - 2 * x) ^ 3 + (1 - 3 * x) ^ 3
        - x * (3 * (1 - x) ^ 3 - 3 * (1 - 2 * x) ^ 3 + (1 - 3 * x) ^ 3)
        = -(x * ((1 - 2 * x) ^ 3 + 2 * x ^ 3)) := by ring
    have h1 : 0 < 1 - 2 * x := by linarith
    have hp : 0 < x * ((1 - 2 * x) ^ 3 + 2 * x ^ 3) := by positivity
    linarith
  · show (1 / 4 : ℚ) * (3 * (1 - 1 / 4) ^ 4 - 3 * (1 - 2 * (1 / 4)) ^ 4 + (1 - 3 * (1 / 4)) ^ 4)
      < (1 - 1 / 4) ^ 4 - 2 * (1 - 2 * (1 / 4)) ^ 4 + (1 - 3 * (1 / 4)) ^ 4
    norm_num
  · show (1 - 1 / 3 : ℚ) ^ 4 - 2 * (1 - 2 * (1 / 3)) ^ 4 + (1 - 3 * (1 / 3)) ^ 4
      < (1 / 3 : ℚ) * (3 * (1 - 1 / 3) ^ 4 - 3 * (1 - 2 * (1 / 3)) ^ 4 + (1 - 3 * (1 / 3)) ^ 4)
    norm_num

import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_20005 : ((∀ f1 f2 : ZMod 3,
  (f1 = f2 → (Finset.univ.filter (fun p : ZMod 3 × ZMod 3 => p.1 ≠ f1 ∧ p.2 ≠ f2 ∧ p.1 = p.2)).card = 2) ∧
  (f1 ≠ f2 → (Finset.univ.filter (fun p : ZMod 3 × ZMod 3 => p.1 ≠ f1 ∧ p.2 ≠ f2 ∧ p.1 = p.2)).card = 1)) ∧
(∀ f1 f2 : ZMod 3, f1 ≠ f2 →
  let s : ZMod 3 := -(f1 + f2);
  (s ≠ f1 ∧ s ≠ f2) ∧
  (∀ c1 c2 : ZMod 3, c1 ≠ f1 → c2 ≠ f2 → c1 = c2 → c1 = s ∧ c2 = s)) ∧
((49 : ℤ) * (5 - 1) < 2 * 100 ∧ 2 * 100 < (51 : ℤ) * (5 - 1) ∧
  (39 : ℤ) * (6 - 1) < 2 * 100 ∧ 2 * 100 < (41 : ℤ) * (6 - 1)) ∧
(∀ d D : ℤ, 4 ≤ d → 0 < D → 2 * D < (d - 1) * D)) := by
  refine ⟨by decide +kernel, ?_, by norm_num, ?_⟩
  · intro f1 f2 h
    dsimp only
    revert f1 f2 h
    decide
  · intro d D hd hD
    nlinarith [mul_pos (by linarith : (0:ℤ) < d - 3) hD]

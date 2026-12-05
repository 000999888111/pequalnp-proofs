import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_20004 : ((∀ D r cex : ℤ,
  let q : ℤ := D - r;
  D * D - q * q = r * (2 * D - r) ∧
  (0 < D → 0 < r → r < D → 0 < cex → 0 < q ∧ q < D ∧ q * q * cex < D * D * cex)) ∧
(∀ D r : ℤ,
  let q : ℤ := D - r;
  let dd : ℤ := D * D;
  let Delta : ℤ := 9 * dd * dd - 4 * q * q * (6 * dd - q * q);
  Delta = (2 * q * q - 6 * dd) * (2 * q * q - 6 * dd) - 27 * dd * dd ∧
  (r = 0 → Delta = -11 * dd * dd)) ∧
(9 * (100 * 100 : ℤ) * (100 * 100) - 4 * (64 * 64) * (6 * (100 * 100) - 64 * 64) < 0 ∧
  0 < 9 * (100 * 100 : ℤ) * (100 * 100) - 4 * (63 * 63) * (6 * (100 * 100) - 63 * 63))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro D r cex q
    refine ⟨by simp only [q]; ring, fun hD hr hrD hc => ?_⟩
    simp only [q]
    have h1 : (D - r) * (D - r) < D * D := by nlinarith [mul_pos hr (by linarith : (0 : ℤ) < 2 * D - r)]
    exact ⟨by linarith, by linarith, mul_lt_mul_of_pos_right h1 hc⟩
  · intro D r q dd Delta
    refine ⟨by simp only [Delta, dd, q]; ring, fun hr => ?_⟩
    simp only [Delta, dd, q]
    subst hr
    ring
  · norm_num

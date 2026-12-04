import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_18538 : ((∀ d : ℕ, 1 ≤ d →
  (d - 1 = 4 ↔ d = 5) ∧ (d - 1 < 4 ↔ d ≤ 4) ∧ (4 < d - 1 ↔ 6 ≤ d)) ∧
(∀ k : ℤ,
  (3 * k - 2) * (k + 1) = 3 * k * k + k - 2 ∧
  (3 * k - 2) * (k + 1) - (k - 1) * (k + 1) = (2 * k - 1) * (k + 1) ∧
  (1 ≤ k → (k - 1) * (k + 1) < (3 * k - 2) * (k + 1))) ∧
(∀ d : ℤ, 2 ≤ d →
  let sig2 : ℤ := (3 * d - 4) * (3 * d - 4) * (d + 2) * (d + 2);
  let noise2 : ℤ := 32 * (d - 1) * (3 * d - 4);
  (d = 2 → sig2 = noise2) ∧ (3 ≤ d → noise2 < sig2))) := by
  refine ⟨fun d hd => by omega, ?_, ?_⟩
  · intro k
    refine ⟨by ring, by ring, ?_⟩
    intro hk
    have h := mul_pos (show 0 < 2*k-1 by omega) (show 0 < k+1 by omega)
    linarith only [show (3*k-2)*(k+1) - (k-1)*(k+1) = (2*k-1)*(k+1) by ring, h]
  · intro d _
    dsimp only
    constructor
    · rintro rfl
      norm_num
    · intro hd
      apply sub_pos.mp
      rw [show (3*d-4)*(3*d-4)*(d+2)*(d+2) - 32*(d-1)*(3*d-4) =
        (3*d-4)*(d-2)*(3*d^2+14*d-8) by ring]
      exact mul_pos (mul_pos (by omega) (by omega)) (by nlinarith [sq_nonneg d])

import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139312

theorem main_aux : ∀ N t : ℕ, t ≤ Nat.clog 2 (N + 1) → 2 ^ (t + 1) - 1 ≤ 4 * N + 3 := by
  intro N t ht
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [zero_add, Nat.clog_one_right] at ht
    have : t = 0 := by omega
    subst this
    norm_num
  · have h2 := Nat.pow_pred_clog_lt_self 2 (x := N + 1) (by omega)
    have hc : 0 < Nat.clog 2 (N + 1) := Nat.clog_pos (by norm_num) (by omega)
    have h1 : 2 ^ t ≤ 2 ^ Nat.clog 2 (N + 1) := Nat.pow_le_pow_right (by norm_num) ht
    have h3 : 2 ^ Nat.clog 2 (N + 1) = 2 * 2 ^ (Nat.clog 2 (N + 1)).pred := by
      rw [← pow_succ']
      congr 1
      exact (Nat.succ_pred_eq_of_pos hc).symm
    have h4 : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ']
    rw [Nat.pred_eq_sub_one] at h2 h3
    omega

end PEqualNP.Outside.L_meta_139312

theorem PEqualNP.Outside.L_meta_139312 : ∀ N t : ℕ, t ≤ Nat.clog 2 (N + 1) → 2 ^ (t + 1) - 1 ≤ 4 * N + 3 :=
  PEqualNP.Outside.L_meta_139312.main_aux

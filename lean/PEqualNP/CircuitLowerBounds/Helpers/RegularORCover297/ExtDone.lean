import PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297.ExtSplit
import PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297.ExtFwd
import PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297.ExtBwd

namespace PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297

open Finset

lemma ext_deg_E {t : ℕ} (ht : 1 ≤ t) {j1 u1 : ℕ} (hj1 : j1 < dVal t) (hu1 : u1 < MVal t) :
    ((Finset.range (dVal t) ×ˢ Finset.range (MVal t)).filter
      (fun p => extAdj t j1 u1 p.1 p.2 = true)).card =
    2 * qVal t - if u1 < rVal t then 1 else 0 := by
  have hd3 := d3_pos t
  have hd_eq := d_eq_three_d3 ht
  have hL_pos : 0 < LVal t := by have := q_lt_L ht; omega
  have hqL := q_lt_L ht
  have hhq := h_lt_q ht
  have h2hL := two_h_lt_L ht
  let a1 : ℕ := j1 % 3
  let x1 : ℕ := extIdx t j1 u1
  have hx1 : x1 < LVal t := extIdx_lt ht hj1 hu1
  have haBound : a1 < 3 := Nat.mod_lt j1 (by omega)
  rw [ext_degree_split ht hj1 hu1, extFwdCard ht haBound hx1, extBwdCard ht haBound hx1]
  have hx_iff : x1 < 2 * hVal t ↔ u1 < rVal t := extIdx_lt_two_h ht hj1
  have ha1_lt : a1 < 3 := Nat.mod_lt j1 (by omega)
  have ha : a1 = 0 ∨ a1 = 1 ∨ a1 = 2 := by omega
  have hqpos : 0 < qVal t := by omega
  have hm : hVal t ≤ x1 ↔ ¬ x1 < hVal t := by omega
  rcases ha with ha | ha | ha <;> by_cases hsmall : x1 < hVal t <;> by_cases hlarge : x1 < 2 * hVal t <;> by_cases hu : u1 < rVal t
  all_goals simp [ha, hm, hsmall, hlarge, hu] <;> omega

end PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297

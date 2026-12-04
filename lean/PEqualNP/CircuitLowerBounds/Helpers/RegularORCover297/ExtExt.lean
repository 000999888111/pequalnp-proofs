import PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297.Incident
import Mathlib.Data.Fintype.Prod
import PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297.ExtDone

namespace PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297

open Finset

lemma countExtExt {t : ℕ} (ht : 1 ≤ t) (cfg : Fin (dVal t) → BlockMode) (x : Fin (nVal t)) (hx_ge : 10 * dVal t ≤ x.val) : (Finset.univ.filter (fun y : Fin (nVal t) =>
        10 * dVal t ≤ y.val ∧ graphAdj t cfg x y = true)).card =
        2 * qVal t - if (x.val-10*dVal t)%MVal t < rVal t then 1 else 0 := by
  have hd := d_ge_three ht
  have hce := core_plus_ext ht
  have hM_pos : 0 < MVal t := by dsimp [MVal]; omega
  let e := x.val - 10 * dVal t
  let j : ℕ := e / MVal t
  let u : ℕ := e % MVal t
  have hj : j < dVal t := div_lt_of_mul hM_pos (by rw [Nat.mul_comm]; have := x.isLt; dsimp [e]; omega)
  have hu : u < MVal t := Nat.mod_lt e hM_pos
  rw [← ext_deg_E ht hj hu]
  refine Finset.card_bij
    (fun y _ => ((y.val - 10 * dVal t) / MVal t, (y.val - 10 * dVal t) % MVal t))
    ?_ ?_ ?_
  · intro y hy
    obtain ⟨hy_ge, hadj⟩ := (Finset.mem_filter.mp hy).2
    have hne : x.val ≠ y.val := by intro h; rw [Fin.ext h, graphAdj_irrefl] at hadj; simp at hadj
    simp only [graphAdj, hne, ↓reduceIte, not_lt.mpr hx_ge, not_lt.mpr hy_ge, and_false] at hadj
    have hlt_j : (y.val - 10 * dVal t) / MVal t < dVal t :=
      div_lt_of_mul hM_pos (by rw [Nat.mul_comm (MVal t) (dVal t)]; have := y.isLt; omega)
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hlt_j, Finset.mem_range.mpr (Nat.mod_lt _ hM_pos)⟩, hadj⟩
  · intro a ha b hb heq
    have ha_ge := (Finset.mem_filter.mp ha).2.1
    have hb_ge := (Finset.mem_filter.mp hb).2.1
    have hd_eq : (a.val - 10 * dVal t) / MVal t = (b.val - 10 * dVal t) / MVal t := congrArg Prod.fst heq
    have hm_eq : (a.val - 10 * dVal t) % MVal t = (b.val - 10 * dVal t) % MVal t := congrArg Prod.snd heq
    have h1 := Nat.div_add_mod (a.val - 10 * dVal t) (MVal t)
    have h2 := Nat.div_add_mod (b.val - 10 * dVal t) (MVal t)
    rw [hd_eq, hm_eq] at h1
    exact Fin.ext (by omega)
  · intro p hp
    have h1 := Finset.mem_filter.mp hp
    have hp1 : p.1 < dVal t := Finset.mem_range.mp (Finset.mem_product.mp h1.1).1
    have hp2 : p.2 < MVal t := Finset.mem_range.mp (Finset.mem_product.mp h1.1).2
    have hadj := h1.2
    have hbound : 10 * dVal t + (MVal t * p.1 + p.2) < nVal t := by
      have : MVal t * p.1 + p.2 < dVal t * MVal t := by
          have hh := Nat.mul_le_mul_left (MVal t) (show p.1 + 1 ≤ dVal t by omega)
          rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (MVal t) (dVal t)] at hh
          omega
      omega
    let y : Fin (nVal t) := ⟨10 * dVal t + (MVal t * p.1 + p.2), hbound⟩
    have hy_ge : 10 * dVal t ≤ y.val := by dsimp [y]; omega
    have hy_div : (y.val - 10 * dVal t) / MVal t = p.1 := by
      dsimp [y]; rw [Nat.add_sub_cancel_left, Nat.mul_add_div hM_pos, Nat.div_eq_of_lt hp2, Nat.add_zero]
    have hy_mod : (y.val - 10 * dVal t) % MVal t = p.2 := by
      dsimp [y]; rw [Nat.add_sub_cancel_left, Nat.mul_add_mod, Nat.mod_eq_of_lt hp2]
    have hne : x.val ≠ y.val := by
      intro h
      have hj_eq : j = p.1 := by dsimp [j, e]; rw [h, hy_div]
      have hu_eq : u = p.2 := by dsimp [u, e]; rw [h, hy_mod]
      rw [hj_eq, hu_eq, extAdj_irrefl] at hadj; simp at hadj
    refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_ge, ?_⟩, Prod.ext hy_div hy_mod⟩
    simp [graphAdj, hne, not_lt.mpr hx_ge, not_lt.mpr hy_ge, hy_div, hy_mod]
    exact hadj

end PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297

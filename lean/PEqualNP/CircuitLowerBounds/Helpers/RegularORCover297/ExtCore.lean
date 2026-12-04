import PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297.Incident
import Mathlib.Data.Fintype.Prod
import PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297.ExtDone

namespace PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297

open Finset

lemma countExtCore {t : ℕ} (ht : 1 ≤ t) (cfg : Fin (dVal t) → BlockMode) (x : Fin (nVal t)) (hx_ge : 10 * dVal t ≤ x.val) : (Finset.univ.filter (fun y : Fin (nVal t) =>
        y.val < 10 * dVal t ∧ graphAdj t cfg x y = true)).card = Du t ((x.val-10*dVal t)%MVal t) := by
  have hd := d_ge_three ht
  have hce := core_plus_ext ht
  have hM_pos : 0 < MVal t := by dsimp [MVal]; omega
  let e := x.val - 10 * dVal t
  let j : ℕ := e / MVal t
  let u : ℕ := e % MVal t
  have hj : j < dVal t := div_lt_of_mul hM_pos (by rw [Nat.mul_comm]; have := x.isLt; dsimp [e]; omega)
  have hu : u < MVal t := Nat.mod_lt e hM_pos
  rw [← cross_deg_E ht hj hu]
  refine Finset.card_bij (fun y _ => (y.val / 10, y.val % 10)) ?_ ?_ ?_
  · intro y hy
    obtain ⟨hylt, hadj⟩ := (Finset.mem_filter.mp hy).2
    have hne : x.val ≠ y.val := by omega
    simp only [graphAdj, hne, ↓reduceIte, hx_ge, hylt, not_lt.mpr hx_ge, and_false, and_true] at hadj
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (Nat.mod_lt _ (by omega))⟩, hadj⟩
  · intro a _ b _ heq
    have hd_eq : a.val / 10 = b.val / 10 := congrArg Prod.fst heq
    have hm_eq : a.val % 10 = b.val % 10 := congrArg Prod.snd heq
    exact Fin.ext (by omega)
  · intro p hp
    have h1 := Finset.mem_filter.mp hp
    have hp1 : p.1 < dVal t := Finset.mem_range.mp (Finset.mem_product.mp h1.1).1
    have hp2 : p.2 < 10 := Finset.mem_range.mp (Finset.mem_product.mp h1.1).2
    have hadj := h1.2
    let y : Fin (nVal t) := ⟨10 * p.1 + p.2, by omega⟩
    have hylt : y.val < 10 * dVal t := by dsimp [y]; omega
    have hne : x.val ≠ y.val := by omega
    have hdiv : y.val / 10 = p.1 := by dsimp [y]; omega
    have hmod : y.val % 10 = p.2 := by dsimp [y]; omega
    refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hylt, ?_⟩, Prod.ext hdiv hmod⟩
    simp only [graphAdj, hne, ↓reduceIte, hx_ge, hylt, not_lt.mpr hx_ge, and_false, and_true]
    rw [hdiv, hmod]; exact hadj

end PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297

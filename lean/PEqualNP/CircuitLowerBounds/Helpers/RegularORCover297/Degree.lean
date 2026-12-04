import PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297.Incident
import PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297.CoreCore
import PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297.CoreExt
import PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297.ExtCore
import PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297.ExtExt

namespace PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297

open Finset

lemma tradeGraph_degree {t : ℕ} (ht : 1 ≤ t) (cfg : Fin (dVal t) → BlockMode) (x : Fin (nVal t)) :
    ((tradeGraph t cfg).filter (fun e => x ∈ e)).card = DVal t := by
  have hd := d_ge_three ht
  rw [edgeCountNbr t cfg x, splitNbr t cfg x]
  by_cases hx : x.val < 10 * dVal t
  · rw [countCoreCore ht cfg x hx, countCoreExt ht cfg x hx]
    have hn := n_eq_61_dd t
    have hnm := n_mod_four t
    have h2D : 2 * DVal t = 61 * dVal t * dVal t - 1 := by dsimp [DVal]; omega
    have hbig : 61 * dVal t * dVal t ≥ 61 * 3 * dVal t := by nlinarith
    dsimp [dCEVal]
    omega
  · have hg : 10 * dVal t ≤ x.val := by omega
    rw [countExtCore ht cfg x hg, countExtExt ht cfg x hg]
    by_cases h : (x.val - 10 * dVal t) % MVal t < rVal t
    · simpa [Du, h, Nat.add_comm] using ext_deg_sum_hi ht
    · simpa [Du, h, Nat.add_comm] using ext_deg_sum_lo ht

end PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297

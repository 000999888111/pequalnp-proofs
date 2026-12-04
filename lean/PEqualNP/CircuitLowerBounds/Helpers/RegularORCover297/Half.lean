import PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297.Degree
import PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297.HalfArith

namespace PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297

open Finset

lemma tradeGraph_mem_halfLayer {t : ℕ} (ht : 1 ≤ t) (cfg : Fin (dVal t) → BlockMode) :
    tradeGraph t cfg ∈ (U t).powersetCard ((nVal t).choose 2 / 2) := by
  exact half_from_degree ht cfg (tradeGraph_degree ht cfg)

end PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297

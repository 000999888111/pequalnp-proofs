import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131124
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [1, 6]⟩, ⟨.not, [8]⟩, ⟨.and, [6, 12]⟩, ⟨.and, [7, 13]⟩, ⟨.not, [11]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [10, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131124

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_131124 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17524599219274623651 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131124.wit (by decide +kernel)

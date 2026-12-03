import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131525
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [2, 5]⟩, ⟨.not, [8]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [3, 10]⟩, ⟨.and, [4, 10]⟩, ⟨.not, [11]⟩, ⟨.or, [9, 14]⟩, ⟨.and, [12, 15]⟩, ⟨.or, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131525

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_131525 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17831985615428063095 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131525.wit (by decide +kernel)

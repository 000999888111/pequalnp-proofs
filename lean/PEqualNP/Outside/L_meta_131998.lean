import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131998
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [6, 9]⟩, ⟨.not, [6]⟩, ⟨.or, [0, 11]⟩, ⟨.or, [1, 10]⟩, ⟨.not, [9]⟩, ⟨.and, [4, 13]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131998

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_131998 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441688565631748891 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131998.wit (by decide +kernel)

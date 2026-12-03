import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131115
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [7, 9]⟩, ⟨.not, [7]⟩, ⟨.not, [6]⟩, ⟨.or, [1, 11]⟩, ⟨.and, [8, 12]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131115

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_131115 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14771769101466261689 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131115.wit (by decide +kernel)

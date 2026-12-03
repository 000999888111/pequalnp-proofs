import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135214
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [7, 4]⟩, ⟨.not, [4]⟩, ⟨.or, [9, 0]⟩, ⟨.and, [10, 6]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [8, 3]⟩, ⟨.or, [13, 12]⟩, ⟨.and, [12, 8]⟩, ⟨.not, [15]⟩, ⟨.or, [16, 11]⟩, ⟨.and, [17, 14]⟩], 18⟩

end PEqualNP.Outside.L_meta_135214

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_135214 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12611766938998486838 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_135214.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_135214.witness],
    by decide, by decide +kernel⟩

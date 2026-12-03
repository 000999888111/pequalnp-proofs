import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135237
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [10, 7]⟩, ⟨.not, [11]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [8, 6]⟩, ⟨.and, [13, 12]⟩, ⟨.not, [14]⟩, ⟨.or, [16, 15]⟩, ⟨.and, [17, 9]⟩], 18⟩

end PEqualNP.Outside.L_meta_135237

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_135237 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (537903576792572450 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_135237.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_135237.witness],
    by decide, by decide +kernel⟩

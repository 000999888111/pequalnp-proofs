import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135274
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [1, 2]⟩, ⟨.not, [9]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [12, 10]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [13, 8]⟩, ⟨.not, [14]⟩, ⟨.and, [16, 11]⟩, ⟨.or, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_135274

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_135274 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13802476281113886270 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_135274.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_135274.witness],
    by decide, by decide +kernel⟩

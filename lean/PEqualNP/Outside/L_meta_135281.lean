import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135281
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [6, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [9, 7]⟩, ⟨.or, [10, 5]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [12, 8]⟩, ⟨.and, [13, 7]⟩, ⟨.or, [7, 4]⟩, ⟨.not, [15]⟩, ⟨.and, [16, 11]⟩, ⟨.or, [17, 14]⟩], 18⟩

end PEqualNP.Outside.L_meta_135281

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_135281 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432283518508769299 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_135281.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_135281.witness],
    by decide, by decide +kernel⟩

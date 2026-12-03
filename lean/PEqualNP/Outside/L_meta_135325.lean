import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135325
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.or, [6, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [9, 2]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [10, 8]⟩, ⟨.and, [12, 7]⟩, ⟨.or, [13, 1]⟩, ⟨.and, [14, 12]⟩, ⟨.or, [14, 11]⟩, ⟨.not, [16]⟩, ⟨.or, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_135325

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_135325 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17339967577303540967 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_135325.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_135325.witness],
    by decide, by decide +kernel⟩

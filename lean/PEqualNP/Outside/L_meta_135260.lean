import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135260
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [8, 5]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 1]⟩, ⟨.and, [11, 10]⟩, ⟨.or, [11, 3]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [14, 9]⟩, ⟨.or, [15, 12]⟩, ⟨.not, [13]⟩, ⟨.or, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_135260

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_135260 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422800004699868287 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_135260.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_135260.witness],
    by decide, by decide +kernel⟩

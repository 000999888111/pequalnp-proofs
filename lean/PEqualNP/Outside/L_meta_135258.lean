import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135258
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [8, 0]⟩, ⟨.and, [0, 2]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [10, 4]⟩, ⟨.not, [12]⟩, ⟨.or, [13, 11]⟩, ⟨.and, [14, 3]⟩, ⟨.or, [14, 10]⟩, ⟨.and, [16, 7]⟩, ⟨.or, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_135258

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_135258 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12249895440591388467 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_135258.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_135258.witness],
    by decide, by decide +kernel⟩

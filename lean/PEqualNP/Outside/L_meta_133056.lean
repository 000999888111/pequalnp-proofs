import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133056
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [1, 5]⟩, ⟨.or, [2, 4]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [7, 0]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [11, 9]⟩, ⟨.or, [11, 4]⟩, ⟨.and, [13, 6]⟩, ⟨.not, [14]⟩, ⟨.or, [15, 10]⟩, ⟨.and, [16, 12]⟩], 17⟩

end PEqualNP.Outside.L_meta_133056

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133056 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13527678583178309391 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_133056.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_133056.witness],
    by decide, by decide +kernel⟩

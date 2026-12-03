import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135304
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.not, [0]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [10, 7]⟩, ⟨.or, [11, 6]⟩, ⟨.and, [11, 6]⟩, ⟨.or, [13, 9]⟩, ⟨.and, [12, 9]⟩, ⟨.not, [14]⟩, ⟨.and, [16, 8]⟩, ⟨.or, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_135304

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_135304 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18419899453792170485 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_135304.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_135304.witness],
    by decide, by decide +kernel⟩

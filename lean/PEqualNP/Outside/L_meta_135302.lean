import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135302
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.not, [1]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [10, 8]⟩, ⟨.not, [11]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [14, 12]⟩, ⟨.or, [13, 3]⟩, ⟨.and, [16, 9]⟩, ⟨.or, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_135302

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_135302 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18211989673870225408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_135302.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_135302.witness],
    by decide, by decide +kernel⟩

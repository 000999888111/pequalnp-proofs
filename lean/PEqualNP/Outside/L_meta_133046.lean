import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133046
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [8, 1]⟩, ⟨.or, [10, 0]⟩, ⟨.and, [12, 9]⟩, ⟨.or, [9, 0]⟩, ⟨.not, [13]⟩, ⟨.and, [15, 14]⟩, ⟨.or, [16, 11]⟩], 17⟩

end PEqualNP.Outside.L_meta_133046

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133046 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14745243271761559569 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_133046.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_133046.witness],
    by decide, by decide +kernel⟩

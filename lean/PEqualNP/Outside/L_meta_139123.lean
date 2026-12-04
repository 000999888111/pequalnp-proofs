import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139123_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 4]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.and, [10, 5]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [12, 9]⟩,
    ⟨.and, [13, 0]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.or, [15, 14]⟩], 16⟩

end PEqualNP.Outside.L_meta_139123_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_139123 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14708980824773012138 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  refine ⟨PEqualNP.Outside.L_meta_139123_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_139123_aux.witness], by decide, ?_⟩
  decide +kernel

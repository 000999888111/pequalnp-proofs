import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17153_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 3]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.and, [9, 0]⟩,
    ⟨.and, [10, 4]⟩,
    ⟨.or, [13, 12]⟩,
    ⟨.or, [11, 6]⟩,
    ⟨.or, [15, 1]⟩,
    ⟨.and, [16, 14]⟩], 17⟩

end PEqualNP.Outside.L_lib_17153_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_17153 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2286888150834645128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17153_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_lib_17153_aux.witness], by decide, ?_⟩
  decide +kernel

import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16524_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 1]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.or, [9, 3]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.or, [12, 11]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [14, 8]⟩,
    ⟨.and, [11, 1]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_lib_16524_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_16524 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1102302656435366604 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16524_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_lib_16524_aux.witness], by decide, ?_⟩
  decide +kernel

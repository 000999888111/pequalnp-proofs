import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17038_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 0]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [8, 5]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.and, [10, 7]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [14, 13]⟩,
    ⟨.and, [15, 11]⟩,
    ⟨.and, [16, 9]⟩], 17⟩

end PEqualNP.Outside.L_lib_17038_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_17038 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18062524143093467650 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17038_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_lib_17038_aux.witness], by decide, ?_⟩
  decide +kernel

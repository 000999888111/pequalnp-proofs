import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16577_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 2]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [12, 11]⟩,
    ⟨.or, [8, 5]⟩,
    ⟨.and, [13, 10]⟩,
    ⟨.and, [14, 1]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_lib_16577_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_16577 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757729582236954833 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16577_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_lib_16577_aux.witness], by decide, ?_⟩
  decide +kernel

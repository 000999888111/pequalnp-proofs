import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16493_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 3]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.and, [12, 11]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [15, 14]⟩,
    ⟨.and, [16, 10]⟩], 17⟩

end PEqualNP.Outside.L_lib_16493_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_16493 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18084769465467142743 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16493_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_lib_16493_aux.witness], by decide, ?_⟩
  decide +kernel

import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139254_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 0]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [10, 7]⟩,
    ⟨.and, [11, 5]⟩,
    ⟨.or, [9, 7]⟩,
    ⟨.or, [13, 8]⟩,
    ⟨.and, [12, 9]⟩,
    ⟨.not, [15]⟩,
    ⟨.and, [16, 14]⟩], 17⟩

end PEqualNP.Outside.L_meta_139254_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_139254 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1057445193280651264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_meta_139254_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_139254_aux.witness], by decide, ?_⟩
  decide +kernel

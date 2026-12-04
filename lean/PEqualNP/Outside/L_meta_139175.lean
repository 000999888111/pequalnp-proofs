import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139175_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.and, [12, 8]⟩,
    ⟨.and, [13, 11]⟩,
    ⟨.or, [15, 14]⟩,
    ⟨.and, [16, 9]⟩], 17⟩

end PEqualNP.Outside.L_meta_139175_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_139175 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (24190235923771588 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_meta_139175_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_139175_aux.witness], by decide, ?_⟩
  decide +kernel

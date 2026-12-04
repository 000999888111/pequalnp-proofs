import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139262_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.and, [8, 2]⟩,
    ⟨.and, [9, 7]⟩,
    ⟨.or, [10, 5]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [13, 2]⟩,
    ⟨.or, [14, 11]⟩,
    ⟨.and, [11, 2]⟩,
    ⟨.and, [15, 12]⟩], 17⟩

end PEqualNP.Outside.L_meta_139262_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_139262 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3707307265890500736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_meta_139262_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_139262_aux.witness], by decide, ?_⟩
  decide +kernel

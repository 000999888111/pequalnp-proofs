import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139226_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 1]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.and, [9, 5]⟩,
    ⟨.or, [11, 4]⟩,
    ⟨.and, [12, 8]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [14, 10]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_139226_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_139226 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1152675209921997482 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_meta_139226_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_139226_aux.witness], by decide, ?_⟩
  decide +kernel

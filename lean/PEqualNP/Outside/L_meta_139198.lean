import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139198_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.and, [11, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [12, 5]⟩,
    ⟨.and, [14, 10]⟩,
    ⟨.and, [13, 3]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_139198_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_139198 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4605774950495338368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_meta_139198_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_139198_aux.witness], by decide, ?_⟩
  decide +kernel

import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139235_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 0]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.and, [11, 6]⟩,
    ⟨.or, [11, 7]⟩,
    ⟨.or, [13, 10]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [14, 8]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_139235_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_139235 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2639170950850556666 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_meta_139235_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_139235_aux.witness], by decide, ?_⟩
  decide +kernel

import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139259_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 1]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [9, 3]⟩,
    ⟨.and, [10, 6]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.or, [12, 8]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [11, 8]⟩,
    ⟨.and, [15, 4]⟩,
    ⟨.or, [16, 14]⟩], 17⟩

end PEqualNP.Outside.L_meta_139259_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_139259 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18191164797967733077 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_meta_139259_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_139259_aux.witness], by decide, ?_⟩
  decide +kernel

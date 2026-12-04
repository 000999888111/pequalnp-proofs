import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139130_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 3]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.and, [9, 5]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.or, [12, 11]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [13, 0]⟩,
    ⟨.or, [15, 14]⟩], 16⟩

end PEqualNP.Outside.L_meta_139130_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_139130 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11710065478670201779 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  refine ⟨PEqualNP.Outside.L_meta_139130_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_139130_aux.witness], by decide, ?_⟩
  decide +kernel

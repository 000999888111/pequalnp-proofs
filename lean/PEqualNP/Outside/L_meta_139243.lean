import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139243_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 0]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [13, 12]⟩,
    ⟨.and, [10, 9]⟩,
    ⟨.and, [14, 11]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_139243_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_139243 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18373499014831196161 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_meta_139243_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_139243_aux.witness], by decide, ?_⟩
  decide +kernel

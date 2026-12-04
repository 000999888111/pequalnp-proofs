import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139203_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 2]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.or, [8, 5]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [12, 11]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [14, 6]⟩,
    ⟨.or, [15, 9]⟩,
    ⟨.and, [16, 13]⟩], 17⟩

end PEqualNP.Outside.L_meta_139203_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_139203 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15632143841560035839 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_meta_139203_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_139203_aux.witness], by decide, ?_⟩
  decide +kernel

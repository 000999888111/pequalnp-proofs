import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139246_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.or, [10, 9]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.or, [13, 2]⟩,
    ⟨.or, [12, 4]⟩,
    ⟨.and, [15, 14]⟩,
    ⟨.and, [16, 11]⟩], 17⟩

end PEqualNP.Outside.L_meta_139246_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_139246 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6043620144810311808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_meta_139246_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_139246_aux.witness], by decide, ?_⟩
  decide +kernel

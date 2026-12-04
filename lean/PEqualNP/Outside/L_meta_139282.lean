import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139282_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 0]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.and, [8, 2]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [10, 8]⟩,
    ⟨.and, [11, 4]⟩,
    ⟨.or, [14, 6]⟩,
    ⟨.and, [13, 12]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_139282_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_139282 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4556798329957690016 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_meta_139282_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_139282_aux.witness], by decide, ?_⟩
  decide +kernel

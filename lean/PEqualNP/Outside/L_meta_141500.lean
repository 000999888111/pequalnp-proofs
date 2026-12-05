import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141500_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 0]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [8, 6]⟩], 9⟩

end PEqualNP.Outside.L_meta_141500_aux

open PEqualNP.Outside.L_meta_141500_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_141500 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085032170105733120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel

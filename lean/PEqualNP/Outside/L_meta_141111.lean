import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141111_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 2]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [1, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 3]⟩], 11⟩

end PEqualNP.Outside.L_meta_141111_aux

open PEqualNP.Outside.L_meta_141111_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_141111 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3963228149503819520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel

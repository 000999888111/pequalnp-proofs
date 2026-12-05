import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140799_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 1]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [7, 3]⟩, ⟨.not, [8]⟩], 9⟩

end PEqualNP.Outside.L_meta_140799_aux

open PEqualNP.Outside.L_meta_140799_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_140799 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4785147619639313 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel

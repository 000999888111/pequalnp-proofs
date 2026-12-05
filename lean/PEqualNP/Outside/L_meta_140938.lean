import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140938_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 1]⟩, ⟨.not, [4]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [8, 5]⟩], 9⟩

end PEqualNP.Outside.L_meta_140938_aux

open PEqualNP.Outside.L_meta_140938_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_140938 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (278159261958144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel

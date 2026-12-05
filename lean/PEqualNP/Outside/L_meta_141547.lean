import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141547_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [8, 0]⟩], 9⟩

end PEqualNP.Outside.L_meta_141547_aux

open PEqualNP.Outside.L_meta_141547_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_141547 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838265713591618186 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel

import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139338_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [6, 8]⟩], 9⟩

end PEqualNP.Outside.L_meta_139338_aux

open PEqualNP.Outside.L_meta_139338_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_139338 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574426966897500160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel

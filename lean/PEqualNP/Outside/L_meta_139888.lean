import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139888_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [0, 8]⟩], 9⟩

end PEqualNP.Outside.L_meta_139888_aux

open PEqualNP.Outside.L_meta_139888_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_139888 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18086450605877885695 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel

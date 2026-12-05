import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141021_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.not, [3]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [8, 1]⟩], 9⟩

end PEqualNP.Outside.L_meta_141021_aux

open PEqualNP.Outside.L_meta_141021_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_141021 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14766965554204691660 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel

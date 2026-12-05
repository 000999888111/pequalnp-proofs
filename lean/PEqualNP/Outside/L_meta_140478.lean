import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140478_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 0]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [7, 1]⟩, ⟨.and, [8, 3]⟩], 9⟩

end PEqualNP.Outside.L_meta_140478_aux

open PEqualNP.Outside.L_meta_140478_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_140478 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14699973486391101440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel

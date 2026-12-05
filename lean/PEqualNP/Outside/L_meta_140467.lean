import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140467_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.not, [5]⟩, ⟨.or, [0, 1]⟩, ⟨.not, [8]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [10, 6]⟩], 11⟩

end PEqualNP.Outside.L_meta_140467_aux

open PEqualNP.Outside.L_meta_140467_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_140467 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18764712181759 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel

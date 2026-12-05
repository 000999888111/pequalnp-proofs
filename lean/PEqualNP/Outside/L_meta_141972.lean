import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141972_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 1]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [9, 4]⟩, ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_141972_aux

open PEqualNP.Outside.L_meta_141972_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_141972 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281470934253567 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel

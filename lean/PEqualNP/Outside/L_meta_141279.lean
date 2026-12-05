import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141279_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [7, 2]⟩, ⟨.not, [8]⟩], 9⟩

end PEqualNP.Outside.L_meta_141279_aux

open PEqualNP.Outside.L_meta_141279_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_141279 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (220398269775151887 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel

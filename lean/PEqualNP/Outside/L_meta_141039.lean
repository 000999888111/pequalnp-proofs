import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141039_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [2, 9]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [10, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_141039_aux

open PEqualNP.Outside.L_meta_141039_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_141039 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446650249087811584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel

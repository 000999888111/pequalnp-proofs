import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144073_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.and, [4, 3]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [8, 6]⟩, ⟨.and, [9, 3]⟩, ⟨.and, [10, 3]⟩], 11⟩

end PEqualNP.Outside.L_meta_144073_aux

open PEqualNP.Outside.L_meta_144073_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_144073 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374910784070270976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel

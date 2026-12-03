import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_131801_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [6, 8]⟩, ⟨.not, [7]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [4, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [5, 13]⟩, ⟨.or, [2, 10]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [11, 15]⟩, ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_131801_aux

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_meta_131801 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18373277982509372255 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  refine ⟨PEqualNP.Outside.L_meta_131801_aux.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_131801_aux.witness]
  · decide +kernel

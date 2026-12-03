import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_131641_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [0, 4]⟩, ⟨.not, [8]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [10]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [2, 13]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [14, 15]⟩, ⟨.and, [9, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131641_aux

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_meta_131641 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (72527819964744688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_meta_131641_aux.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_131641_aux.witness]
  · decide +kernel

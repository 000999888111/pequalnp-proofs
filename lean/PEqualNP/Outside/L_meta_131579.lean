import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_131579_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [0, 4]⟩, ⟨.not, [8]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [2, 10]⟩, ⟨.not, [10]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [4, 12]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [9, 14]⟩, ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131579_aux

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_meta_131579 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4315927544878160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_meta_131579_aux.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_131579_aux.witness]
  · decide +kernel

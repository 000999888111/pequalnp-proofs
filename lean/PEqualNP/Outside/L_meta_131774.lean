import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_131774_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [1, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [0, 10]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [9, 12]⟩, ⟨.not, [13]⟩, ⟨.and, [11, 15]⟩, ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131774_aux

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_meta_131774 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3044198323332088004 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_meta_131774_aux.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_131774_aux.witness]
  · decide +kernel

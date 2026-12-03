import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_131609_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [8]⟩, ⟨.not, [7]⟩, ⟨.and, [2, 11]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_131609_aux

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_meta_131609 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6196676753193166028 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  refine ⟨PEqualNP.Outside.L_meta_131609_aux.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_131609_aux.witness]
  · decide +kernel

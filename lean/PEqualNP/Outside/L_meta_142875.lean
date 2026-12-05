import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142875_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 0]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [5, 7]⟩, ⟨.not, [4]⟩, ⟨.or, [9, 1]⟩, ⟨.or, [8, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_142875_aux

open PEqualNP.Outside.L_meta_142875_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_142875 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374405003835932671 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel

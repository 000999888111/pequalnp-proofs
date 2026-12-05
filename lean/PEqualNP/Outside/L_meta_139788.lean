import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139788_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [1, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [0, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_139788_aux

open PEqualNP.Outside.L_meta_139788_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_139788 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13546757309245407231 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel

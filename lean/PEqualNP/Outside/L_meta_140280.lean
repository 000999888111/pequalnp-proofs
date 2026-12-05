import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140280_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [4, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_140280_aux

open PEqualNP.Outside.L_meta_140280_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_140280 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18430981479305052160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel

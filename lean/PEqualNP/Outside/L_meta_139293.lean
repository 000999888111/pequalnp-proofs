import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139293_aux

-- one explicit circuit with 12 gates (engine/families/findc6: annealing or exact synthesis), replayed on all 64 inputs below
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [1, 5]⟩, ⟨.not, [8]⟩, ⟨.and, [0, 8]⟩, ⟨.and, [10, 7]⟩, ⟨.or, [9, 4]⟩, ⟨.not, [10]⟩, ⟨.and, [3, 13]⟩, ⟨.or, [14, 2]⟩, ⟨.and, [15, 12]⟩, ⟨.or, [16, 11]⟩], 17⟩

end PEqualNP.Outside.L_meta_139293_aux

open PEqualNP.Outside.L_meta_139293_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_139293 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17866530323013090232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel

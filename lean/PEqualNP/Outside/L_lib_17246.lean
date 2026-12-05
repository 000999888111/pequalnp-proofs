import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17246_aux

-- one explicit circuit with 11 gates (engine/families/findc6: annealing or exact synthesis), replayed on all 64 inputs below
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [1, 0]⟩, ⟨.or, [9, 0]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [12, 7]⟩, ⟨.and, [10, 13]⟩, ⟨.not, [14]⟩, ⟨.and, [15, 11]⟩], 16⟩

end PEqualNP.Outside.L_lib_17246_aux

open PEqualNP.Outside.L_lib_17246_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_17246 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1270280764862954154 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel

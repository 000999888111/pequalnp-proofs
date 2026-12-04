import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139176_aux

-- one explicit circuit with 12 gates (engine/families/findc6: annealing or exact synthesis), replayed on all 64 inputs below
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.and, [5, 1]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [9, 0]⟩, ⟨.or, [1, 11]⟩, ⟨.and, [3, 11]⟩, ⟨.and, [12, 8]⟩, ⟨.not, [14]⟩, ⟨.or, [15, 13]⟩, ⟨.and, [16, 10]⟩], 17⟩

end PEqualNP.Outside.L_meta_139176_aux

open PEqualNP.Outside.L_meta_139176_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_139176 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13488715208179385091 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel

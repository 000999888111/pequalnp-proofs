import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17322_aux
open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.or, [5, 3]⟩, ⟨.and, [2, 0]⟩, ⟨.and, [8, 5]⟩, ⟨.not, [9]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [11, 10]⟩, ⟨.or, [2, 0]⟩, ⟨.or, [6, 3]⟩, ⟨.not, [14]⟩, ⟨.and, [15, 13]⟩, ⟨.or, [16, 12]⟩], 17⟩
end PEqualNP.Outside.L_lib_17322_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_17322 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6872295664718498866 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  let w := PEqualNP.Outside.L_lib_17322_aux.witness
  refine ⟨w, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [w, PEqualNP.Outside.L_lib_17322_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

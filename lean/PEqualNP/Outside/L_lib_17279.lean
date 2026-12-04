import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17279_aux
open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.or, [2, 0]⟩, ⟨.not, [6]⟩, ⟨.or, [4, 2]⟩, ⟨.and, [8, 1]⟩, ⟨.and, [9, 6]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [11, 3]⟩, ⟨.or, [12, 10]⟩, ⟨.and, [5, 4]⟩, ⟨.and, [14, 3]⟩, ⟨.not, [15]⟩, ⟨.and, [16, 13]⟩], 17⟩
end PEqualNP.Outside.L_lib_17279_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_17279 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (56512428057871808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  let w := PEqualNP.Outside.L_lib_17279_aux.witness
  refine ⟨w, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [w, PEqualNP.Outside.L_lib_17279_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

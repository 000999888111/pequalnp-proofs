import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17067_aux
open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.not, [5]⟩, ⟨.or, [4, 1]⟩, ⟨.or, [4, 2]⟩, ⟨.and, [8, 6]⟩, ⟨.and, [9, 7]⟩, ⟨.or, [3, 0]⟩, ⟨.or, [11, 10]⟩, ⟨.not, [12]⟩, ⟨.or, [5, 1]⟩, ⟨.and, [14, 8]⟩, ⟨.and, [15, 3]⟩, ⟨.or, [16, 13]⟩], 17⟩
end PEqualNP.Outside.L_lib_17067_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_17067 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18398876103977517077 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  let w := PEqualNP.Outside.L_lib_17067_aux.witness
  refine ⟨w, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [w, PEqualNP.Outside.L_lib_17067_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

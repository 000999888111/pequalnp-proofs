import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16892_aux
open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.or, [6, 3]⟩, ⟨.not, [7]⟩, ⟨.or, [5, 0]⟩, ⟨.not, [9]⟩, ⟨.and, [9, 2]⟩, ⟨.or, [11, 8]⟩, ⟨.or, [1, 0]⟩, ⟨.and, [13, 4]⟩, ⟨.or, [14, 10]⟩, ⟨.or, [15, 3]⟩, ⟨.and, [16, 12]⟩], 17⟩
end PEqualNP.Outside.L_lib_16892_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_16892 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361077499047419925 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  let w := PEqualNP.Outside.L_lib_16892_aux.witness
  refine ⟨w, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [w, PEqualNP.Outside.L_lib_16892_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

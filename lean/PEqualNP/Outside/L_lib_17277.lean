import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17277_aux
open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.or, [3, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [3, 2]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [9, 0]⟩, ⟨.and, [10, 5]⟩, ⟨.or, [4, 0]⟩, ⟨.not, [12]⟩, ⟨.and, [13, 7]⟩, ⟨.and, [12, 1]⟩, ⟨.or, [15, 14]⟩, ⟨.or, [16, 11]⟩], 17⟩
end PEqualNP.Outside.L_lib_17277_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_17277 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18370177038029719693 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  let w := PEqualNP.Outside.L_lib_17277_aux.witness
  refine ⟨w, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [w, PEqualNP.Outside.L_lib_17277_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

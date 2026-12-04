import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139182_aux
open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.or, [3, 1]⟩, ⟨.and, [1, 0]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 6]⟩, ⟨.or, [9, 4]⟩, ⟨.and, [3, 2]⟩, ⟨.and, [11, 5]⟩, ⟨.not, [12]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [14, 5]⟩, ⟨.and, [15, 13]⟩, ⟨.and, [16, 10]⟩], 17⟩
end PEqualNP.Outside.L_meta_139182_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_139182 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1152648021130355200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  let w := PEqualNP.Outside.L_meta_139182_aux.witness
  refine ⟨w, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [w, PEqualNP.Outside.L_meta_139182_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

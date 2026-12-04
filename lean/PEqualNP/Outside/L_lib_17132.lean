import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17132_aux
open PEqualNP.CircuitLowerBounds

def answer : Circuit := ⟨[⟨.not,[0]⟩,
  ⟨.and,[5,6]⟩,
  ⟨.and,[3,4]⟩,
  ⟨.or,[2,8]⟩,
  ⟨.or,[7,9]⟩,
  ⟨.and,[0,1]⟩,
  ⟨.or,[2,3]⟩,
  ⟨.and,[4,5]⟩,
  ⟨.and,[12,13]⟩,
  ⟨.or,[11,14]⟩,
  ⟨.not,[15]⟩,
  ⟨.and,[10,16]⟩], 17⟩

end PEqualNP.Outside.L_lib_17132_aux

theorem PEqualNP.Outside.L_lib_17132 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1536522259034224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  refine ⟨PEqualNP.Outside.L_lib_17132_aux.answer, ?_, by decide +kernel, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_lib_17132_aux.answer, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
  · decide +kernel

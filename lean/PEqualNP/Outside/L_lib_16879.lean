import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16879_aux
open PEqualNP.CircuitLowerBounds

def answer : Circuit := ⟨[⟨.or,[2,4]⟩,
  ⟨.and,[0,5]⟩,
  ⟨.not,[7]⟩,
  ⟨.and,[6,8]⟩,
  ⟨.or,[3,9]⟩,
  ⟨.not,[10]⟩,
  ⟨.and,[0,1]⟩,
  ⟨.and,[6,12]⟩,
  ⟨.and,[3,8]⟩,
  ⟨.or,[13,14]⟩,
  ⟨.or,[11,15]⟩], 16⟩

end PEqualNP.Outside.L_lib_16879_aux

theorem PEqualNP.Outside.L_lib_16879 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15972813980306046863 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  refine ⟨PEqualNP.Outside.L_lib_16879_aux.answer, ?_, by decide +kernel, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_lib_16879_aux.answer, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
  · decide +kernel

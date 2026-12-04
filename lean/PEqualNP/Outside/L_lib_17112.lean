import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17112_aux
open PEqualNP.CircuitLowerBounds

def answer : Circuit := ⟨[⟨.or,[2,3]⟩,
  ⟨.and,[5,6]⟩,
  ⟨.or,[0,7]⟩,
  ⟨.and,[2,4]⟩,
  ⟨.or,[0,3]⟩,
  ⟨.and,[9,10]⟩,
  ⟨.not,[11]⟩,
  ⟨.not,[6]⟩,
  ⟨.or,[1,4]⟩,
  ⟨.or,[13,14]⟩,
  ⟨.and,[12,15]⟩,
  ⟨.and,[8,16]⟩], 17⟩

end PEqualNP.Outside.L_lib_17112_aux

theorem PEqualNP.Outside.L_lib_17112 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1106421826596800650 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  refine ⟨PEqualNP.Outside.L_lib_17112_aux.answer, ?_, by decide +kernel, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_lib_17112_aux.answer, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
  · decide +kernel

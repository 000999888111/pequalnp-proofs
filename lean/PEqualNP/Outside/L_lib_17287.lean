import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17287_aux
open PEqualNP.CircuitLowerBounds

def answer : Circuit := ⟨[⟨.or,[1,5]⟩,
  ⟨.and,[0,2]⟩,
  ⟨.or,[6,7]⟩,
  ⟨.and,[2,6]⟩,
  ⟨.not,[9]⟩,
  ⟨.and,[4,10]⟩,
  ⟨.and,[8,11]⟩,
  ⟨.not,[7]⟩,
  ⟨.or,[0,3]⟩,
  ⟨.and,[13,14]⟩,
  ⟨.and,[6,15]⟩,
  ⟨.or,[12,16]⟩], 17⟩

end PEqualNP.Outside.L_lib_17287_aux

theorem PEqualNP.Outside.L_lib_17287 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6849798056622967816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  refine ⟨PEqualNP.Outside.L_lib_17287_aux.answer, ?_, by decide +kernel, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_lib_17287_aux.answer, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
  · decide +kernel

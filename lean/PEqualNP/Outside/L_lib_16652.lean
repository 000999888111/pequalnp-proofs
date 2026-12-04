import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16652_aux
open PEqualNP.CircuitLowerBounds

def answer : Circuit := ⟨[⟨.and,[3,4]⟩,
  ⟨.or,[1,2]⟩,
  ⟨.or,[6,7]⟩,
  ⟨.not,[8]⟩,
  ⟨.not,[0]⟩,
  ⟨.and,[2,10]⟩,
  ⟨.or,[9,11]⟩,
  ⟨.and,[1,5]⟩,
  ⟨.and,[4,13]⟩,
  ⟨.and,[0,6]⟩,
  ⟨.or,[14,15]⟩,
  ⟨.or,[12,16]⟩], 17⟩

end PEqualNP.Outside.L_lib_16652_aux

theorem PEqualNP.Outside.L_lib_16652 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18365489425587327827 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  refine ⟨PEqualNP.Outside.L_lib_16652_aux.answer, ?_, by decide +kernel, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_lib_16652_aux.answer, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
  · decide +kernel

import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17176_aux
open PEqualNP.CircuitLowerBounds

def answer : Circuit := ⟨[⟨.not,[0]⟩,
  ⟨.and,[3,5]⟩,
  ⟨.and,[1,4]⟩,
  ⟨.and,[7,8]⟩,
  ⟨.or,[2,9]⟩,
  ⟨.and,[6,10]⟩,
  ⟨.or,[0,4]⟩,
  ⟨.or,[7,8]⟩,
  ⟨.not,[13]⟩,
  ⟨.and,[12,14]⟩,
  ⟨.or,[11,15]⟩], 16⟩

end PEqualNP.Outside.L_lib_17176_aux

theorem PEqualNP.Outside.L_lib_17176 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6085296558116698874 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  refine ⟨PEqualNP.Outside.L_lib_17176_aux.answer, ?_, by decide +kernel, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_lib_17176_aux.answer, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
  · decide +kernel

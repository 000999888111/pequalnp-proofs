import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16866_aux
open PEqualNP.CircuitLowerBounds

def answer : Circuit := ⟨[⟨.not,[4]⟩,
  ⟨.or,[3,6]⟩,
  ⟨.and,[0,4]⟩,
  ⟨.or,[2,8]⟩,
  ⟨.and,[1,9]⟩,
  ⟨.and,[7,10]⟩,
  ⟨.not,[11]⟩,
  ⟨.and,[2,5]⟩,
  ⟨.or,[0,3]⟩,
  ⟨.or,[13,14]⟩,
  ⟨.and,[12,15]⟩], 16⟩

end PEqualNP.Outside.L_lib_16866_aux

theorem PEqualNP.Outside.L_lib_16866 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4033605935538257706 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  refine ⟨PEqualNP.Outside.L_lib_16866_aux.answer, ?_, by decide +kernel, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_lib_16866_aux.answer, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
  · decide +kernel

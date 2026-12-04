import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16473_aux
open PEqualNP.CircuitLowerBounds

def answer : Circuit := ⟨[⟨.not,[3]⟩,
  ⟨.or,[0,2]⟩,
  ⟨.and,[6,7]⟩,
  ⟨.or,[1,8]⟩,
  ⟨.not,[7]⟩,
  ⟨.and,[1,5]⟩,
  ⟨.not,[11]⟩,
  ⟨.and,[4,12]⟩,
  ⟨.and,[3,5]⟩,
  ⟨.or,[13,14]⟩,
  ⟨.or,[10,15]⟩,
  ⟨.and,[9,16]⟩], 17⟩

end PEqualNP.Outside.L_lib_16473_aux

theorem PEqualNP.Outside.L_lib_16473 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14715173153470809092 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  refine ⟨PEqualNP.Outside.L_lib_16473_aux.answer, ?_, by decide +kernel, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_lib_16473_aux.answer, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
  · decide +kernel

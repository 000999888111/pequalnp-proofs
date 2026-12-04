import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16564_aux
open PEqualNP.CircuitLowerBounds

def answer : Circuit := ⟨[⟨.or,[4,5]⟩,
  ⟨.and,[1,6]⟩,
  ⟨.and,[2,7]⟩,
  ⟨.not,[3]⟩,
  ⟨.and,[1,9]⟩,
  ⟨.or,[0,10]⟩,
  ⟨.and,[4,5]⟩,
  ⟨.and,[2,9]⟩,
  ⟨.or,[12,13]⟩,
  ⟨.not,[14]⟩,
  ⟨.and,[11,15]⟩,
  ⟨.or,[8,16]⟩], 17⟩

end PEqualNP.Outside.L_lib_16564_aux

theorem PEqualNP.Outside.L_lib_16564 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13889359425234184718 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  refine ⟨PEqualNP.Outside.L_lib_16564_aux.answer, ?_, by decide +kernel, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_lib_16564_aux.answer, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
  · decide +kernel

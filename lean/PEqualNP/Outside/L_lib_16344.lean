import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16344_aux
open PEqualNP.CircuitLowerBounds

def answer : Circuit := ⟨[⟨.and,[0,4]⟩,
  ⟨.or,[5,6]⟩,
  ⟨.or,[2,3]⟩,
  ⟨.and,[7,8]⟩,
  ⟨.not,[0]⟩,
  ⟨.and,[1,5]⟩,
  ⟨.or,[2,11]⟩,
  ⟨.not,[12]⟩,
  ⟨.and,[1,4]⟩,
  ⟨.or,[13,14]⟩,
  ⟨.and,[10,15]⟩,
  ⟨.or,[9,16]⟩], 17⟩

end PEqualNP.Outside.L_lib_16344_aux

theorem PEqualNP.Outside.L_lib_16344 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18443929263542699269 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  refine ⟨PEqualNP.Outside.L_lib_16344_aux.answer, ?_, by decide +kernel, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_lib_16344_aux.answer, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
  · decide +kernel

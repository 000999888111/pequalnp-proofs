import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17139_aux
open PEqualNP.CircuitLowerBounds

def answer : Circuit := ⟨[⟨.or,[0,3]⟩,
  ⟨.and,[2,6]⟩,
  ⟨.or,[1,2]⟩,
  ⟨.not,[8]⟩,
  ⟨.or,[5,9]⟩,
  ⟨.or,[7,10]⟩,
  ⟨.or,[1,4]⟩,
  ⟨.and,[3,4]⟩,
  ⟨.and,[0,13]⟩,
  ⟨.not,[14]⟩,
  ⟨.and,[12,15]⟩,
  ⟨.and,[11,16]⟩], 17⟩

end PEqualNP.Outside.L_lib_17139_aux

theorem PEqualNP.Outside.L_lib_17139 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6196896790200172672 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  refine ⟨PEqualNP.Outside.L_lib_17139_aux.answer, ?_, by decide +kernel, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_lib_17139_aux.answer, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
  · decide +kernel

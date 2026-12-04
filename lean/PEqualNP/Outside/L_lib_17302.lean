import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17302

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[
    ⟨.and, [0, 3]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [8, 13]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [12, 16]⟩], 17⟩

end PEqualNP.Outside.L_lib_17302

theorem PEqualNP.Outside.L_lib_17302 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442427394149301043 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17302.witness, ?_, ?_, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_lib_17302.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
  · decide +kernel

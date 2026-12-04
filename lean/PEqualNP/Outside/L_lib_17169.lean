import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17169

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [2, 4]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.or, [3, 14]⟩,
    ⟨.or, [1, 15]⟩,
    ⟨.and, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_lib_17169

set_option maxRecDepth 10000 in
theorem PEqualNP.Outside.L_lib_17169 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (66445602231965156 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  refine ⟨PEqualNP.Outside.L_lib_17169.witness, ?_, by decide +kernel, by decide +kernel⟩
  intro g hg
  simp only [PEqualNP.Outside.L_lib_17169.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

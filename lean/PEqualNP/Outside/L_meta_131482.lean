import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_131482

def circuit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [1,5]⟩, ⟨.and, [0,3]⟩, ⟨.or, [2,4]⟩, ⟨.or, [6,8]⟩,
    ⟨.and, [2,6]⟩, ⟨.and, [4,10]⟩, ⟨.not, [9]⟩, ⟨.not, [10]⟩,
    ⟨.or, [7,12]⟩, ⟨.and, [13,14]⟩, ⟨.or, [11,15]⟩], 16⟩

end PEqualNP.Outside.L_meta_131482

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_131482 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16915567495140650767 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  refine ⟨PEqualNP.Outside.L_meta_131482.circuit, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_131482.circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with h|h|h|h|h|h|h|h|h|h|h <;> subst g <;> simp
  · decide +kernel

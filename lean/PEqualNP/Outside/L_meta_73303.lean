import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73303

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.not, [8]⟩,
    ⟨.and, [4, 10]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [16, 17]⟩,
    ⟨.or, [15, 18]⟩,
    ⟨.or, [19, 5]⟩], 20⟩

end PEqualNP.Outside.L_meta_73303

theorem PEqualNP.Outside.L_meta_73303 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24624291 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73303.witness, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_73303.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

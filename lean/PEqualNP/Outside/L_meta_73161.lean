import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73161

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [2, 3]⟩,
    ⟨.and, [10, 8]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [14, 5]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [17, 7]⟩,
    ⟨.or, [16, 18]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [20, 6]⟩,
    ⟨.or, [19, 21]⟩], 22⟩

end PEqualNP.Outside.L_meta_73161

theorem PEqualNP.Outside.L_meta_73161 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24620229 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73161.witness, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_73161.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

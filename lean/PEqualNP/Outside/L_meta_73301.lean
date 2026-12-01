import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73301

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.not, [0]⟩,
    ⟨.and, [10, 7]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [13, 16]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [18, 8]⟩,
    ⟨.or, [17, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_73301

theorem PEqualNP.Outside.L_meta_73301 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24624259 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73301.witness, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_73301.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

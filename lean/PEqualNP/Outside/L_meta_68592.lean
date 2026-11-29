import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68592

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [0, 2]⟩,
     ⟨.or, [1, 4]⟩,
     ⟨.or, [3, 12]⟩,
     ⟨.or, [5, 12]⟩,
     ⟨.or, [2, 13]⟩,
     ⟨.or, [4, 14]⟩,
     ⟨.or, [13, 14]⟩,
     ⟨.or, [13, 15]⟩,
     ⟨.and, [6, 13]⟩,
     ⟨.and, [7, 15]⟩,
     ⟨.and, [8, 18]⟩,
     ⟨.and, [9, 19]⟩,
     ⟨.and, [10, 16]⟩,
     ⟨.and, [11, 17]⟩,
     ⟨.or, [20, 21]⟩,
     ⟨.or, [22, 23]⟩,
     ⟨.or, [24, 25]⟩,
     ⟨.or, [26, 27]⟩,
     ⟨.or, [28, 29]⟩], 30⟩

end PEqualNP.Outside.L_meta_68592

theorem PEqualNP.Outside.L_meta_68592 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 26 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 11770521454 (6 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_68592.witness, ?_, ?_, by decide +kernel, ?_⟩
  · simp [PEqualNP.Outside.L_meta_68592.witness, PEqualNP.MetaComplexity.Monotone2]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel

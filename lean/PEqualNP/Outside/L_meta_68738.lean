import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68738

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [6, 7]⟩,
     ⟨.or, [8, 11]⟩,
     ⟨.or, [10, 12]⟩,
     ⟨.or, [9, 13]⟩,
     ⟨.or, [7, 10]⟩,
     ⟨.or, [11, 14]⟩,
     ⟨.or, [12, 15]⟩,
     ⟨.or, [13, 14]⟩,
     ⟨.or, [13, 16]⟩,
     ⟨.and, [0, 18]⟩,
     ⟨.and, [1, 19]⟩,
     ⟨.and, [2, 17]⟩,
     ⟨.and, [3, 15]⟩,
     ⟨.and, [4, 20]⟩,
     ⟨.and, [5, 14]⟩,
     ⟨.or, [21, 22]⟩,
     ⟨.or, [23, 24]⟩,
     ⟨.or, [25, 26]⟩,
     ⟨.or, [27, 28]⟩,
     ⟨.or, [29, 30]⟩], 31⟩

end PEqualNP.Outside.L_meta_68738

theorem PEqualNP.Outside.L_meta_68738 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 28 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 21318811119 (6 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_68738.witness, ?_, ?_, by decide +kernel, ?_⟩
  · simp [PEqualNP.Outside.L_meta_68738.witness, PEqualNP.MetaComplexity.Monotone2]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel

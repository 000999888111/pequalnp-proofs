import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68470

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [7, 11]⟩,
     ⟨.or, [8, 12]⟩,
     ⟨.or, [6, 13]⟩,
     ⟨.or, [7, 10]⟩,
     ⟨.or, [8, 9]⟩,
     ⟨.or, [9, 13]⟩,
     ⟨.or, [10, 14]⟩,
     ⟨.and, [0, 16]⟩,
     ⟨.and, [1, 14]⟩,
     ⟨.and, [2, 17]⟩,
     ⟨.and, [3, 12]⟩,
     ⟨.and, [4, 15]⟩,
     ⟨.and, [5, 18]⟩,
     ⟨.or, [19, 20]⟩,
     ⟨.or, [21, 22]⟩,
     ⟨.or, [23, 24]⟩,
     ⟨.or, [25, 26]⟩,
     ⟨.or, [27, 28]⟩], 29⟩

end PEqualNP.Outside.L_meta_68470

theorem PEqualNP.Outside.L_meta_68470 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 59366894028 (6 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_68470.witness, ?_, ?_, by decide +kernel, ?_⟩
  · simp [PEqualNP.Outside.L_meta_68470.witness, PEqualNP.MetaComplexity.Monotone2]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel

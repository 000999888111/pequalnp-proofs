import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68364

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [6, 8]⟩,
     ⟨.or, [7, 10]⟩,
     ⟨.or, [9, 13]⟩,
     ⟨.or, [11, 12]⟩,
     ⟨.or, [6, 11]⟩,
     ⟨.or, [7, 15]⟩,
     ⟨.or, [8, 14]⟩,
     ⟨.or, [9, 10]⟩,
     ⟨.or, [12, 13]⟩,
     ⟨.or, [12, 19]⟩,
     ⟨.or, [14, 16]⟩,
     ⟨.and, [0, 17]⟩,
     ⟨.and, [1, 18]⟩,
     ⟨.and, [2, 20]⟩,
     ⟨.and, [3, 22]⟩,
     ⟨.and, [4, 21]⟩,
     ⟨.and, [5, 15]⟩,
     ⟨.or, [23, 24]⟩,
     ⟨.or, [25, 26]⟩,
     ⟨.or, [27, 28]⟩,
     ⟨.or, [29, 30]⟩,
     ⟨.or, [31, 32]⟩], 33⟩

end PEqualNP.Outside.L_meta_68364

theorem PEqualNP.Outside.L_meta_68364 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 28 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 40230549415 (6 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_68364.witness, ?_, ?_, by decide +kernel, ?_⟩
  · simp [PEqualNP.Outside.L_meta_68364.witness, PEqualNP.MetaComplexity.Monotone2]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel

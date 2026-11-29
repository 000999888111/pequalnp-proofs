import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_65218 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19444962 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[
    ⟨.or, [5, 7]⟩,
    ⟨.or, [10, 6]⟩,
    ⟨.or, [10, 8]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.and, [1, 11]⟩,
    ⟨.and, [2, 12]⟩,
    ⟨.and, [3, 13]⟩,
    ⟨.and, [4, 14]⟩,
    ⟨.or, [15, 16]⟩,
    ⟨.or, [17, 18]⟩,
    ⟨.or, [20, 21]⟩,
    ⟨.or, [22, 19]⟩], 23⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide
  · decide +kernel

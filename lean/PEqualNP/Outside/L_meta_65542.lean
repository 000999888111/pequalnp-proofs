import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_65542 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20358374 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [6, 7]⟩,
       ⟨.or, [5, 10]⟩,
       ⟨.or, [5, 8]⟩,
       ⟨.or, [7, 12]⟩,
       ⟨.or, [5, 6]⟩,
       ⟨.or, [9, 14]⟩,
       ⟨.and, [0, 10]⟩,
       ⟨.and, [1, 11]⟩,
       ⟨.and, [2, 12]⟩,
       ⟨.and, [3, 13]⟩,
       ⟨.and, [4, 15]⟩,
       ⟨.or, [16, 17]⟩,
       ⟨.or, [18, 19]⟩,
       ⟨.or, [20, 21]⟩,
       ⟨.or, [22, 23]⟩], 24⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel

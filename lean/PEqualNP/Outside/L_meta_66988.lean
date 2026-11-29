import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_66988 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 67144158583 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [7, 8]⟩,
       ⟨.or, [10, 11]⟩,
       ⟨.or, [12, 13]⟩,
       ⟨.or, [6, 14]⟩,
       ⟨.or, [9, 14]⟩,
       ⟨.or, [7, 11]⟩,
       ⟨.or, [9, 11]⟩,
       ⟨.or, [6, 13]⟩,
       ⟨.or, [8, 19]⟩,
       ⟨.and, [0, 15]⟩,
       ⟨.and, [1, 20]⟩,
       ⟨.and, [2, 18]⟩,
       ⟨.and, [3, 12]⟩,
       ⟨.and, [4, 17]⟩,
       ⟨.and, [5, 16]⟩,
       ⟨.or, [21, 22]⟩,
       ⟨.or, [27, 23]⟩,
       ⟨.or, [28, 24]⟩,
       ⟨.or, [29, 25]⟩,
       ⟨.or, [30, 26]⟩], 31⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel

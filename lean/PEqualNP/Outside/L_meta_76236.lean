import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

theorem PEqualNP.Outside.L_meta_76236 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 23785884839 (6 * i.val + j.val)) C := by
  let C : Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [22, 11]⟩, ⟨.and, [17, 18]⟩, ⟨.and, [14, 21]⟩, ⟨.and, [15, 19]⟩, ⟨.and, [16, 20]⟩, ⟨.and, [13, 8]⟩, ⟨.and, [12, 23]⟩, ⟨.or, [24, 25]⟩, ⟨.or, [30, 26]⟩, ⟨.or, [31, 27]⟩, ⟨.or, [32, 28]⟩, ⟨.or, [33, 29]⟩], 34⟩
  refine ⟨C, ?_, ?_, by decide, ?_⟩
  · simp [C, Monotone2]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide
  · decide +kernel

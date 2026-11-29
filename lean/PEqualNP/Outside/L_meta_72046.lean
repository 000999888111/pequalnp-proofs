import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

theorem PEqualNP.Outside.L_meta_72046 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21608869 (5 * i.val + j.val)) C := by
  let C : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [13, 9]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [15, 8]⟩, ⟨.and, [4, 12]⟩, ⟨.and, [2, 16]⟩, ⟨.and, [3, 14]⟩, ⟨.and, [10, 11]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [17, 18]⟩, ⟨.or, [22, 19]⟩, ⟨.or, [23, 20]⟩, ⟨.or, [24, 21]⟩], 25⟩
  refine ⟨C, ?_, ?_, by decide, ?_⟩
  · simp [C, FanInTwo]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide
  · decide +kernel

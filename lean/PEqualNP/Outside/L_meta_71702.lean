import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

theorem PEqualNP.Outside.L_meta_71702 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20494631 (5 * i.val + j.val)) C := by
  let C : Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [13, 7]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [15, 8]⟩, ⟨.and, [1, 11]⟩, ⟨.and, [10, 12]⟩, ⟨.and, [2, 16]⟩, ⟨.and, [0, 14]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [17, 18]⟩, ⟨.or, [22, 19]⟩, ⟨.or, [23, 20]⟩, ⟨.or, [24, 21]⟩], 25⟩
  refine ⟨C, ?_, ?_, by decide, ?_⟩
  · simp [C, FanInTwo]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide
  · decide +kernel

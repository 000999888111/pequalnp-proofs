import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

theorem PEqualNP.Outside.L_meta_71678 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20430317 (5 * i.val + j.val)) C := by
  let C : Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.or, [10, 3]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [12, 9]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [14, 8]⟩, ⟨.or, [11, 0]⟩, ⟨.and, [4, 13]⟩, ⟨.and, [16, 15]⟩, ⟨.and, [11, 6]⟩, ⟨.or, [17, 18]⟩, ⟨.or, [20, 19]⟩], 21⟩
  refine ⟨C, ?_, ?_, by decide, ?_⟩
  · simp [C, FanInTwo]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide
  · decide +kernel

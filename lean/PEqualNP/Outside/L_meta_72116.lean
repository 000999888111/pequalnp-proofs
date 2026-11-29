import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

theorem PEqualNP.Outside.L_meta_72116 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21609965 (5 * i.val + j.val)) C := by
  let C : Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [10, 0]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [13, 9]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [15, 8]⟩, ⟨.and, [4, 11]⟩, ⟨.and, [3, 14]⟩, ⟨.and, [12, 16]⟩, ⟨.and, [10, 6]⟩, ⟨.or, [17, 18]⟩, ⟨.or, [21, 19]⟩, ⟨.or, [22, 20]⟩], 23⟩
  refine ⟨C, ?_, ?_, by decide, ?_⟩
  · simp [C, FanInTwo]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide
  · decide +kernel

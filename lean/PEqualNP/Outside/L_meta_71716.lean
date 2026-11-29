import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

theorem PEqualNP.Outside.L_meta_71716 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20494759 (5 * i.val + j.val)) C := by
  let C : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [16, 4]⟩, ⟨.and, [12, 14]⟩, ⟨.and, [11, 15]⟩, ⟨.and, [17, 6]⟩, ⟨.and, [10, 13]⟩, ⟨.or, [18, 19]⟩, ⟨.or, [22, 20]⟩, ⟨.or, [23, 21]⟩], 24⟩
  refine ⟨C, ?_, ?_, by decide, ?_⟩
  · simp [C, FanInTwo]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide
  · decide +kernel

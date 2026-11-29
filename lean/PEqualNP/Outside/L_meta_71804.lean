import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

theorem PEqualNP.Outside.L_meta_71804 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20495815 (5 * i.val + j.val)) C := by
  let C : Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [14, 7]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [16, 8]⟩, ⟨.and, [12, 13]⟩, ⟨.and, [11, 17]⟩, ⟨.and, [10, 15]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [18, 19]⟩, ⟨.or, [22, 20]⟩, ⟨.or, [23, 21]⟩], 24⟩
  refine ⟨C, ?_, ?_, by decide, ?_⟩
  · simp [C, FanInTwo]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide
  · decide +kernel

import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

-- Five rectangles of the table, each an AND of an OR of rows and an OR of columns (rows 2,3 x cols 1,4; rows 0,3 x
-- col 5; row 0 x cols 2,3; rows 1,4 x col 4; row 1 x cols 0,3): 11 gates, joined by 4 OR gates, 15 in all.
theorem PEqualNP.Outside.L_meta_67532 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 281618028 (6 * i.val + j.val)) C := by
  let C : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [11, 15]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [0, 17]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [10, 19]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [1, 21]⟩, ⟨.or, [14, 16]⟩, ⟨.or, [23, 18]⟩, ⟨.or, [24, 20]⟩, ⟨.or, [25, 22]⟩], 26⟩
  refine ⟨C, ?_, ?_, by decide, ?_⟩
  · simp [C, Monotone2]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide
  · decide +kernel

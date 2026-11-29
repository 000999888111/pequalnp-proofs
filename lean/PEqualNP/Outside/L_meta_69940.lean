import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

theorem PEqualNP.Outside.L_meta_69940 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9636963 (5 * i.val + j.val)) C := by
  let C : Circuit := ⟨[⟨.or, [3, 6]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [8, 11]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [9, 15]⟩, ⟨.not, [16]⟩, ⟨.and, [14, 17]⟩], 18⟩
  refine ⟨C, ?_, ?_, by decide, ?_⟩
  · simp [C, FanInTwo]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide
  · decide +kernel

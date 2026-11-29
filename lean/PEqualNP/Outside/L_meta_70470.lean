import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

theorem PEqualNP.Outside.L_meta_70470 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16065764 (5 * i.val + j.val)) C := by
  let C : Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [14, 7]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [11, 12]⟩, ⟨.and, [3, 13]⟩, ⟨.and, [10, 15]⟩, ⟨.or, [16, 17]⟩, ⟨.or, [20, 18]⟩, ⟨.or, [21, 19]⟩], 22⟩
  refine ⟨C, ?_, ?_, by decide, ?_⟩
  · simp [C, FanInTwo]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide
  · decide +kernel

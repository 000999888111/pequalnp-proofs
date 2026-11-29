import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

theorem PEqualNP.Outside.L_meta_74751 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983753 (5 * i.val + j.val)) C := by
  let C : Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [17, 4]⟩, ⟨.and, [10, 16]⟩, ⟨.and, [12, 14]⟩, ⟨.and, [18, 13]⟩, ⟨.and, [11, 15]⟩, ⟨.or, [19, 20]⟩, ⟨.or, [23, 21]⟩, ⟨.or, [24, 22]⟩], 25⟩
  refine ⟨C, ?_, ?_, by decide, ?_⟩
  · simp [C, FanInTwo]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide
  · decide +kernel

import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

theorem PEqualNP.Outside.L_meta_72248 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658375 (5 * i.val + j.val)) C := by
  let C : Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [16, 4]⟩, ⟨.and, [11, 15]⟩, ⟨.and, [12, 14]⟩, ⟨.and, [17, 13]⟩, ⟨.and, [10, 6]⟩, ⟨.or, [18, 19]⟩, ⟨.or, [22, 20]⟩, ⟨.or, [23, 21]⟩], 24⟩
  refine ⟨C, ?_, ?_, by decide, ?_⟩
  · simp [C, FanInTwo]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide
  · decide +kernel

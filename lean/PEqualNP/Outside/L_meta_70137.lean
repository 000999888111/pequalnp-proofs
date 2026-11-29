import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_70137 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10789127 (5 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 8]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [2, 14]⟩, ⟨.or, [7, 15]⟩, ⟨.or, [1, 16]⟩, ⟨.and, [17, 10]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [18, 19]⟩], 20⟩
  refine ⟨C, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, C]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

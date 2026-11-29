import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_70039 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9706561 (5 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 8]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [0, 12]⟩, ⟨.or, [3, 12]⟩, ⟨.or, [5, 14]⟩, ⟨.or, [7, 15]⟩, ⟨.and, [16, 10]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [17, 18]⟩], 19⟩
  refine ⟨C, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, C]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

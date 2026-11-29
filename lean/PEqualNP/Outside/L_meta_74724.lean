import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_74724 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983457 (5 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 8]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [7, 12]⟩, ⟨.or, [10, 13]⟩, ⟨.and, [13, 10]⟩, ⟨.and, [14, 11]⟩, ⟨.or, [5, 15]⟩, ⟨.or, [17, 16]⟩], 18⟩
  refine ⟨C, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, C]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

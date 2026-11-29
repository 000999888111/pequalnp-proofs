import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_69866 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 8590435 (5 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [7, 12]⟩, ⟨.or, [10, 13]⟩, ⟨.and, [10, 13]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [11, 14]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [18, 17]⟩], 19⟩
  refine ⟨C, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, C]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

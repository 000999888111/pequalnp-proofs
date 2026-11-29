import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_70204 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11771043 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[
      ⟨.not, [1]⟩,
      ⟨.and, [6, 10]⟩,
      ⟨.or, [0, 4]⟩,
      ⟨.not, [12]⟩,
      ⟨.and, [7, 13]⟩,
      ⟨.and, [4, 8]⟩,
      ⟨.or, [5, 11]⟩,
      ⟨.or, [14, 16]⟩,
      ⟨.or, [15, 17]⟩], 18⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel

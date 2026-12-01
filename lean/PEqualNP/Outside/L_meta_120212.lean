import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_120212 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20423841 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.and, [7, 1]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [11, 10]⟩, ⟨.or, [9, 6]⟩, ⟨.not, [9]⟩, ⟨.and, [3, 14]⟩, ⟨.or, [5, 12]⟩, ⟨.and, [4, 13]⟩, ⟨.or, [17, 15]⟩, ⟨.or, [16, 18]⟩], 19⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide
  · decide +kernel

import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_120222 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20427139 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [7, 8]⟩, ⟨.or, [4, 0]⟩, ⟨.and, [9, 4]⟩, ⟨.not, [11]⟩, ⟨.or, [3, 11]⟩, ⟨.and, [10, 13]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [16, 14]⟩, ⟨.or, [17, 12]⟩, ⟨.or, [15, 18]⟩], 19⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide
  · decide +kernel

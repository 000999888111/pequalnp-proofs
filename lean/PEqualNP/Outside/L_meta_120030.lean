import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_120030 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18319426 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.and, [9, 4]⟩, ⟨.and, [10, 9]⟩, ⟨.not, [4]⟩, ⟨.and, [6, 12]⟩, ⟨.and, [4, 5]⟩, ⟨.not, [9]⟩, ⟨.or, [13, 11]⟩, ⟨.or, [16, 14]⟩, ⟨.and, [3, 15]⟩, ⟨.or, [17, 18]⟩], 19⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide
  · decide +kernel

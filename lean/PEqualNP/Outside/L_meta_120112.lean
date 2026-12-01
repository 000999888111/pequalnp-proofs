import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_120112 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18398371 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [4, 3]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [9, 10]⟩, ⟨.not, [9]⟩, ⟨.or, [2, 11]⟩, ⟨.or, [5, 12]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [16, 13]⟩, ⟨.or, [17, 18]⟩], 19⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide
  · decide +kernel

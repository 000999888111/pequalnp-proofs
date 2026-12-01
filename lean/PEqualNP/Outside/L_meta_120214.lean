import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_120214 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20423843 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [1, 9]⟩, ⟨.or, [2, 10]⟩, ⟨.not, [11]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [13, 10]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [16, 12]⟩, ⟨.or, [17, 15]⟩, ⟨.or, [14, 5]⟩, ⟨.or, [18, 19]⟩], 20⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide
  · decide +kernel

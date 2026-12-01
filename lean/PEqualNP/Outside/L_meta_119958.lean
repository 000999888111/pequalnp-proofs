import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_119958 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18128070 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [0, 1]⟩, ⟨.or, [10, 2]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [9, 4]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [12, 11]⟩, ⟨.or, [15, 13]⟩, ⟨.not, [10]⟩, ⟨.or, [16, 14]⟩, ⟨.and, [5, 17]⟩, ⟨.or, [18, 19]⟩], 20⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide
  · decide +kernel

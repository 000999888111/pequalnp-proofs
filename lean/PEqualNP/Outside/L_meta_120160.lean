import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_120160 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20290725 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [1, 9]⟩, ⟨.or, [10, 0]⟩, ⟨.or, [7, 4]⟩, ⟨.not, [11]⟩, ⟨.and, [6, 13]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [11, 2]⟩, ⟨.or, [15, 14]⟩, ⟨.and, [16, 12]⟩, ⟨.or, [18, 17]⟩, ⟨.or, [5, 19]⟩], 20⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide
  · decide +kernel

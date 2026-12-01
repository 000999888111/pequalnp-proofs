import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_120166 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20292837 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [2, 7]⟩, ⟨.or, [10, 3]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [12, 10]⟩, ⟨.or, [1, 12]⟩, ⟨.or, [6, 4]⟩, ⟨.not, [13]⟩, ⟨.and, [15, 16]⟩, ⟨.and, [14, 11]⟩, ⟨.or, [18, 5]⟩, ⟨.or, [19, 17]⟩], 20⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide
  · decide +kernel

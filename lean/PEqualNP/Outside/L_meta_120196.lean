import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_120196 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20362660 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [0, 6]⟩, ⟨.or, [9, 9]⟩, ⟨.or, [11, 10]⟩, ⟨.not, [12]⟩, ⟨.or, [4, 7]⟩, ⟨.not, [4]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [12, 5]⟩, ⟨.and, [14, 17]⟩, ⟨.or, [18, 16]⟩], 19⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide
  · decide +kernel

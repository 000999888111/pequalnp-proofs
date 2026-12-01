import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_120216 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20423845 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [0, 1]⟩, ⟨.or, [7, 2]⟩, ⟨.not, [9]⟩, ⟨.and, [12, 3]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [14, 4]⟩, ⟨.or, [10, 8]⟩, ⟨.or, [13, 5]⟩, ⟨.and, [16, 11]⟩, ⟨.or, [17, 18]⟩, ⟨.or, [15, 19]⟩], 20⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide
  · decide +kernel

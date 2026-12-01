import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_120158 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20290723 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [1, 8]⟩, ⟨.and, [4, 9]⟩, ⟨.not, [1]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [10, 2]⟩, ⟨.and, [12, 6]⟩, ⟨.and, [5, 5]⟩, ⟨.or, [16, 15]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [17, 18]⟩, ⟨.or, [19, 11]⟩], 20⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide
  · decide +kernel

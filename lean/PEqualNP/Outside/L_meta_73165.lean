import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_73165 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24620259 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [0, 2]⟩, ⟨.or, [3, 2]⟩, ⟨.and, [7, 10]⟩, ⟨.or, [12, 9]⟩, ⟨.not, [8]⟩, ⟨.not, [13]⟩, ⟨.or, [15, 4]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [17, 16]⟩], 18⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide
  · decide +kernel

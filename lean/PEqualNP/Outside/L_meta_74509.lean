import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_74509 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33139939 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [6, 5]⟩, ⟨.and, [3, 9]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [1, 12]⟩, ⟨.or, [14, 13]⟩, ⟨.or, [15, 11]⟩, ⟨.or, [16, 4]⟩, ⟨.or, [17, 10]⟩], 18⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2]
  · decide +kernel
  · decide
  · decide +kernel

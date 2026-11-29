import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_81219 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 66000229661 (6 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [5, 2]⟩, ⟨.or, [8, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [14, 0]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [13, 7]⟩, ⟨.and, [6, 15]⟩, ⟨.and, [13, 16]⟩, ⟨.and, [15, 13]⟩, ⟨.and, [15, 9]⟩, ⟨.and, [1, 13]⟩, ⟨.or, [19, 20]⟩, ⟨.or, [17, 10]⟩, ⟨.or, [6, 16]⟩, ⟨.or, [22, 24]⟩, ⟨.and, [12, 25]⟩, ⟨.or, [27, 23]⟩, ⟨.or, [21, 26]⟩, ⟨.or, [28, 29]⟩, ⟨.or, [18, 30]⟩], 31⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2]
  · decide +kernel
  · decide
  · decide +kernel

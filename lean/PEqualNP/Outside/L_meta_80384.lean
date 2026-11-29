import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_80384 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 64762077093 (6 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [1, 6]⟩, ⟨.and, [4, 10]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [10, 5]⟩, ⟨.or, [8, 15]⟩, ⟨.or, [5, 14]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [12, 11]⟩, ⟨.or, [18, 3]⟩, ⟨.or, [17, 12]⟩, ⟨.or, [14, 10]⟩, ⟨.and, [21, 20]⟩, ⟨.or, [13, 23]⟩, ⟨.or, [22, 0]⟩, ⟨.or, [24, 16]⟩, ⟨.and, [19, 25]⟩, ⟨.or, [26, 27]⟩], 28⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2]
  · decide +kernel
  · decide
  · decide +kernel

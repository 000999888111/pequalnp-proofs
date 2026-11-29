import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_73187 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22661615 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [5, 7]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [7, 12]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [3, 14]⟩, ⟨.or, [15, 16]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [3, 16]⟩, ⟨.and, [11, 20]⟩, ⟨.and, [4, 13]⟩, ⟨.or, [19, 21]⟩, ⟨.or, [22, 23]⟩], 24⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel

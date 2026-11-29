import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_75144 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33074403 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.not, [3]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [7, 12]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [8, 14]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [9, 16]⟩, ⟨.or, [5, 11]⟩, ⟨.or, [18, 13]⟩, ⟨.or, [19, 15]⟩, ⟨.or, [20, 17]⟩], 21⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel

import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_71800 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20495813 (5 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 7]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [7, 13]⟩, ⟨.or, [10, 14]⟩, ⟨.and, [0, 10]⟩, ⟨.and, [1, 14]⟩, ⟨.and, [2, 15]⟩, ⟨.and, [3, 11]⟩, ⟨.and, [4, 12]⟩, ⟨.or, [16, 17]⟩, ⟨.or, [21, 18]⟩, ⟨.or, [22, 19]⟩, ⟨.or, [23, 20]⟩], 24⟩
  refine ⟨C, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, C]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

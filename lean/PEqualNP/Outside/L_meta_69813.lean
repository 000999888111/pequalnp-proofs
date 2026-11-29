import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_69813 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7572545 (5 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [3, 4]⟩,
      ⟨.or, [2, 10]⟩,
      ⟨.or, [0, 11]⟩,
      ⟨.or, [1, 11]⟩,
      ⟨.and, [5, 12]⟩,
      ⟨.and, [6, 13]⟩,
      ⟨.and, [7, 10]⟩,
      ⟨.or, [14, 15]⟩,
      ⟨.or, [17, 16]⟩], 18⟩
  refine ⟨C, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, C]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel

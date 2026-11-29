import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_70514 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16166118 (5 * i.val + j.val)) C) := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.not, [0]⟩, ⟨.and, [5, 10]⟩, ⟨.not, [3]⟩,
      ⟨.and, [6, 12]⟩, ⟨.not, [2]⟩, ⟨.and, [7, 14]⟩,
      ⟨.or, [2, 3]⟩, ⟨.or, [16, 4]⟩, ⟨.and, [8, 17]⟩,
      ⟨.or, [11, 13]⟩, ⟨.or, [19, 15]⟩, ⟨.or, [20, 18]⟩], 21⟩
  refine ⟨circuit, ?_, ?_, ?_, ?_⟩
  · simp [circuit, PEqualNP.MetaComplexity.FanInTwo]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide
  · decide +kernel

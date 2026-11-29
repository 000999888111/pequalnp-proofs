import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_70475 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16096289 (5 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or,[2,8]⟩, ⟨.or,[6,7]⟩, ⟨.or,[3,4]⟩, ⟨.or,[10,4]⟩, ⟨.or,[6,10]⟩,
      ⟨.and,[11,13]⟩, ⟨.or,[5,15]⟩, ⟨.and,[14,12]⟩, ⟨.or,[16,17]⟩],18⟩
  refine ⟨C, ?_, ?_, by decide, ?_⟩
  · simp [C, PEqualNP.MetaComplexity.FanInTwo]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel

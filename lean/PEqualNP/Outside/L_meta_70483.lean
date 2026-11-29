import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_70483 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16096416 (5 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or,[5,6]⟩, ⟨.or,[5,7]⟩, ⟨.or,[10,8]⟩, ⟨.and,[2,10]⟩,
      ⟨.or,[1,2]⟩, ⟨.or,[13,3]⟩, ⟨.or,[14,4]⟩, ⟨.or,[15,4]⟩,
      ⟨.and,[11,16]⟩, ⟨.and,[12,17]⟩, ⟨.or,[18,19]⟩],20⟩
  refine ⟨C, ?_, ?_, by decide, ?_⟩
  · simp [C, PEqualNP.MetaComplexity.FanInTwo]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel

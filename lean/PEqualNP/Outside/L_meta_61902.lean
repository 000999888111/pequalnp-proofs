import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_61902 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 5344288 (5 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
    ⟨.not, [0]⟩, ⟨.and, [5, 10]⟩, ⟨.or, [2, 3]⟩,
    ⟨.and, [6, 12]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [11, 13]⟩,
    ⟨.or, [15, 14]⟩], 16⟩
  refine ⟨C, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, C]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel

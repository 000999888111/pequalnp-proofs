import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_61910 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 5344322 (5 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
    ⟨.or, [2, 3]⟩, ⟨.or, [10, 4]⟩, ⟨.and, [5, 11]⟩,
    ⟨.not, [4]⟩, ⟨.and, [6, 13]⟩, ⟨.and, [7, 4]⟩,
    ⟨.or, [12, 14]⟩, ⟨.or, [16, 15]⟩], 17⟩
  refine ⟨C, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, C]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel

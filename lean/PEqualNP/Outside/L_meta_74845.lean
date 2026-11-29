import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_74845 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 27058927 (5 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [5, 11]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [7, 13]⟩, ⟨.or, [8, 14]⟩, ⟨.or, [9, 14]⟩, ⟨.and, [0, 15]⟩, ⟨.and, [1, 16]⟩, ⟨.and, [2, 11]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [17, 18]⟩, ⟨.or, [21, 19]⟩, ⟨.or, [22, 20]⟩], 23⟩
  refine ⟨C, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, C]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

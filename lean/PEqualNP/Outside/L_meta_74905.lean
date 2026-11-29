import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_74905 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29080997 (5 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.or, [2, 10]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [4, 12]⟩, ⟨.or, [0, 12]⟩, ⟨.or, [3, 14]⟩, ⟨.and, [11, 6]⟩, ⟨.and, [15, 7]⟩, ⟨.and, [13, 8]⟩, ⟨.and, [10, 9]⟩, ⟨.or, [5, 16]⟩, ⟨.or, [20, 17]⟩, ⟨.or, [21, 18]⟩, ⟨.or, [22, 19]⟩], 23⟩
  refine ⟨C, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, C]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

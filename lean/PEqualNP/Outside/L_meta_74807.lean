import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_74807 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26985963 (5 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [4, 12]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [4, 14]⟩, ⟨.and, [11, 6]⟩, ⟨.and, [10, 7]⟩, ⟨.and, [13, 8]⟩, ⟨.and, [15, 9]⟩, ⟨.or, [5, 16]⟩, ⟨.or, [20, 17]⟩, ⟨.or, [21, 18]⟩, ⟨.or, [22, 19]⟩], 23⟩
  refine ⟨C, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, C]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

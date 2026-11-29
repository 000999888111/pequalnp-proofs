import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_72072 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21609703 (5 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [7, 12]⟩, ⟨.or, [8, 13]⟩, ⟨.or, [9, 12]⟩, ⟨.and, [10, 13]⟩, ⟨.and, [2, 14]⟩, ⟨.and, [3, 15]⟩, ⟨.and, [4, 11]⟩, ⟨.or, [16, 17]⟩, ⟨.or, [20, 18]⟩, ⟨.or, [21, 19]⟩], 22⟩
  refine ⟨C, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, C]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

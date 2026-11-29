import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_75184 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33141923 (5 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 6]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [8, 11]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [0, 10]⟩, ⟨.and, [1, 11]⟩, ⟨.and, [2, 12]⟩, ⟨.and, [3, 13]⟩, ⟨.or, [4, 14]⟩, ⟨.or, [18, 15]⟩, ⟨.or, [19, 16]⟩, ⟨.or, [20, 17]⟩], 21⟩
  refine ⟨C, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, C]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

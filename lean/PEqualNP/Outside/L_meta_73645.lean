import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_73645 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 25840175 (5 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [12, 15]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [11, 17]⟩, ⟨.or, [10, 18]⟩, ⟨.and, [10, 16]⟩, ⟨.and, [11, 14]⟩, ⟨.and, [19, 12]⟩, ⟨.or, [20, 21]⟩, ⟨.or, [23, 22]⟩], 24⟩
  refine ⟨C, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, C]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

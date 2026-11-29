import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_73495 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24690150 (5 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [5, 11]⟩, ⟨.or, [8, 14]⟩, ⟨.and, [0, 11]⟩, ⟨.and, [10, 15]⟩, ⟨.and, [3, 12]⟩, ⟨.and, [4, 13]⟩, ⟨.or, [16, 17]⟩, ⟨.or, [20, 18]⟩, ⟨.or, [21, 19]⟩], 22⟩
  refine ⟨C, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, C]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

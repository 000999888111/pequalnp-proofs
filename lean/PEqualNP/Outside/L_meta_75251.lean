import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_75251 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33148527 (5 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 6]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [3, 12]⟩, ⟨.or, [7, 13]⟩, ⟨.or, [8, 14]⟩, ⟨.and, [15, 11]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [17, 16]⟩], 18⟩
  refine ⟨C, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, C]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

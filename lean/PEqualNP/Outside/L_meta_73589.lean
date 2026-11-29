import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_73589 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24755683 (5 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [11, 7]⟩, ⟨.and, [10, 8]⟩, ⟨.and, [12, 9]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [17, 15]⟩, ⟨.or, [18, 16]⟩], 19⟩
  refine ⟨C, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, C]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

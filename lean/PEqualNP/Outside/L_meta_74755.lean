import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_74755 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983777 (5 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.or, [1, 10]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [4, 13]⟩, ⟨.and, [11, 6]⟩, ⟨.and, [10, 7]⟩, ⟨.and, [14, 8]⟩, ⟨.and, [12, 9]⟩, ⟨.or, [5, 15]⟩, ⟨.or, [19, 16]⟩, ⟨.or, [20, 17]⟩, ⟨.or, [21, 18]⟩], 22⟩
  refine ⟨C, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, C]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

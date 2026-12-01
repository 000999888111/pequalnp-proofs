import PEqualNP.Defs

-- Circuit found by SAT exact synthesis (kissat) on the one-row-one-column inputs; checked by evaluation (decide).
theorem PEqualNP.Outside.L_meta_120086 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18393415 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [3, 4]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [9, 12]⟩, ⟨.or, [11, 14]⟩, ⟨.not, [15]⟩, ⟨.or, [5, 14]⟩, ⟨.and, [13, 17]⟩, ⟨.or, [16, 18]⟩], 19⟩, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

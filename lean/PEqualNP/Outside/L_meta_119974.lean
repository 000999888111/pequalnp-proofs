import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_119974 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18129159 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [6, 7]⟩, ⟨.and, [10, 0]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [3, 13]⟩, ⟨.not, [13]⟩, ⟨.and, [5, 14]⟩, ⟨.and, [8, 15]⟩, ⟨.or, [16, 17]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [19, 18]⟩], 20⟩, ?_, by decide, by decide, by decide⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]

import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_120146 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19445158 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [6, 7]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [3, 12]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [4, 15]⟩, ⟨.not, [15]⟩, ⟨.and, [14, 17]⟩, ⟨.or, [16, 18]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [20, 19]⟩], 21⟩, ?_, by decide, by decide, by decide⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]

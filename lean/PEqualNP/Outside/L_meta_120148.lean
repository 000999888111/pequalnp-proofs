import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_120148 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19448269 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [0, 3]⟩, ⟨.and, [5, 10]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [6, 12]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [9, 14]⟩, ⟨.not, [14]⟩, ⟨.or, [15, 17]⟩, ⟨.and, [16, 18]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [20, 19]⟩], 21⟩, ?_, by decide, by decide, by decide⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]

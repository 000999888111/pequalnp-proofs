import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_80004 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 49888799241 (6 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [6, 8]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [4, 14]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [0, 16]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [18, 19]⟩, ⟨.and, [5, 20]⟩, ⟨.or, [18, 11]⟩, ⟨.and, [3, 22]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [24, 11]⟩, ⟨.and, [2, 25]⟩, ⟨.and, [1, 19]⟩, ⟨.or, [15, 17]⟩, ⟨.or, [21, 23]⟩, ⟨.or, [26, 27]⟩, ⟨.or, [28, 29]⟩, ⟨.or, [31, 30]⟩], 32⟩, ?_, by decide, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.Monotone2]

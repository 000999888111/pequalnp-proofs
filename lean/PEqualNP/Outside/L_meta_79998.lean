import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_79998 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 59588652306 (6 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [6, 7]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [14, 10]⟩, ⟨.and, [4, 15]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [12, 17]⟩, ⟨.or, [18, 11]⟩, ⟨.and, [5, 19]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [21, 11]⟩, ⟨.and, [2, 22]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [0, 24]⟩, ⟨.or, [17, 11]⟩, ⟨.and, [1, 26]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [3, 28]⟩, ⟨.or, [16, 20]⟩, ⟨.or, [23, 25]⟩, ⟨.or, [27, 29]⟩, ⟨.or, [30, 31]⟩, ⟨.or, [33, 32]⟩], 34⟩, ?_, by decide, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.Monotone2]

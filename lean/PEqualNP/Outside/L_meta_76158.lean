import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_76158 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 55906495650 (6 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [1, 8]⟩, ⟨.or, [2, 11]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [0, 14]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [12, 16]⟩, ⟨.or, [13, 16]⟩, ⟨.or, [4, 18]⟩, ⟨.or, [15, 16]⟩, ⟨.and, [15, 17]⟩, ⟨.or, [3, 21]⟩, ⟨.or, [13, 22]⟩, ⟨.and, [19, 20]⟩, ⟨.or, [10, 24]⟩, ⟨.and, [23, 25]⟩], 26⟩, ?_, by decide, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.Monotone2]

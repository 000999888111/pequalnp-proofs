import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_80810 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 51370703343 (6 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [0, 5]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [13, 4]⟩, ⟨.or, [8, 3]⟩, ⟨.or, [15, 7]⟩, ⟨.or, [15, 2]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [18, 17]⟩, ⟨.and, [19, 14]⟩, ⟨.or, [18, 1]⟩, ⟨.and, [21, 16]⟩, ⟨.or, [22, 20]⟩, ⟨.or, [23, 6]⟩, ⟨.or, [24, 11]⟩], 25⟩, ?_, by decide, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.Monotone2]

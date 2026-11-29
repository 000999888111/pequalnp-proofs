import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_80956 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 66045079609 (6 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [9, 10]⟩, ⟨.or, [5, 3]⟩, ⟨.and, [11, 4]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [5, 0]⟩, ⟨.or, [15, 8]⟩, ⟨.or, [14, 13]⟩, ⟨.and, [18, 17]⟩, ⟨.or, [15, 12]⟩, ⟨.and, [20, 16]⟩, ⟨.or, [21, 19]⟩, ⟨.or, [22, 2]⟩], 23⟩, ?_, by decide, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.Monotone2]

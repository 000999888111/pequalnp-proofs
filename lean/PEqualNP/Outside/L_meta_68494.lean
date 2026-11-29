import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_68494 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 40055293616 (6 * i.val + j.val)) C) := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [1, 3]⟩, ⟨.or, [12, 4]⟩, ⟨.or, [7, 10]⟩,
      ⟨.and, [13, 14]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [8, 11]⟩,
      ⟨.and, [16, 17]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [19, 6]⟩,
      ⟨.or, [8, 9]⟩, ⟨.and, [3, 21]⟩, ⟨.or, [0, 2]⟩,
      ⟨.and, [23, 10]⟩, ⟨.and, [1, 9]⟩, ⟨.and, [0, 11]⟩,
      ⟨.or, [15, 18]⟩, ⟨.or, [27, 20]⟩, ⟨.or, [28, 22]⟩,
      ⟨.or, [29, 24]⟩, ⟨.or, [30, 25]⟩, ⟨.or, [31, 26]⟩], 32⟩
  refine ⟨circuit, ?_, ?_, ?_, ?_⟩
  · simp [circuit, PEqualNP.MetaComplexity.Monotone2]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide
  · decide +kernel

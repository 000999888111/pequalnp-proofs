import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_66560 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 61449353165 (6 * i.val + j.val)) C) := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [1, 5]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [1, 4]⟩,
      ⟨.or, [12, 0]⟩, ⟨.or, [15, 2]⟩, ⟨.or, [13, 14]⟩,
      ⟨.or, [14, 0]⟩, ⟨.or, [13, 5]⟩, ⟨.and, [16, 6]⟩,
      ⟨.and, [17, 7]⟩, ⟨.and, [18, 8]⟩, ⟨.and, [12, 10]⟩,
      ⟨.and, [19, 11]⟩, ⟨.or, [20, 21]⟩, ⟨.or, [25, 22]⟩,
      ⟨.or, [26, 23]⟩, ⟨.or, [27, 24]⟩, ⟨.or, [28, 9]⟩], 29⟩
  refine ⟨circuit, ?_, ?_, ?_, ?_⟩
  · simp [circuit, PEqualNP.MetaComplexity.Monotone2]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide
  · decide +kernel

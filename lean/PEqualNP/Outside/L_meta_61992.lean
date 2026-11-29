import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_61992 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 59699165469 (6 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 2]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.and, [0, 10]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.and, [11, 16]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [7, 18]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.and, [20, 21]⟩,
    ⟨.or, [6, 11]⟩,
    ⟨.and, [5, 23]⟩,
    ⟨.or, [8, 14]⟩,
    ⟨.or, [15, 25]⟩,
    ⟨.or, [17, 26]⟩,
    ⟨.or, [19, 27]⟩,
    ⟨.or, [22, 28]⟩,
    ⟨.or, [24, 29]⟩], 30⟩
  refine ⟨C, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, C]
  · decide
  · decide

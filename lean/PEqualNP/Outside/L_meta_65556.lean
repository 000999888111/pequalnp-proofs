import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_65556 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20359364 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[
      ⟨.or, [1, 0]⟩, ⟨.and, [10, 7]⟩, ⟨.or, [2, 5]⟩,
      ⟨.or, [12, 9]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [13, 14]⟩,
      ⟨.or, [14, 7]⟩, ⟨.or, [16, 12]⟩, ⟨.or, [1, 17]⟩,
      ⟨.or, [6, 15]⟩, ⟨.or, [19, 3]⟩, ⟨.or, [20, 11]⟩,
      ⟨.and, [18, 21]⟩], 22⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel

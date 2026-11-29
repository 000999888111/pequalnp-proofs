import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64264 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18160802 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[
      ⟨.and, [8, 3]⟩, ⟨.or, [9, 2]⟩, ⟨.or, [11, 1]⟩,
      ⟨.and, [12, 5]⟩, ⟨.or, [0, 11]⟩, ⟨.or, [5, 3]⟩,
      ⟨.or, [15, 14]⟩, ⟨.or, [4, 13]⟩, ⟨.or, [17, 6]⟩,
      ⟨.and, [12, 7]⟩, ⟨.or, [18, 10]⟩, ⟨.and, [16, 20]⟩,
      ⟨.or, [19, 21]⟩], 22⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel

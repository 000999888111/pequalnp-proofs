import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_68086 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 13113017070 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [2, 5]⟩, ⟨.or, [4, 12]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [13, 14]⟩,
      ⟨.or, [0, 1]⟩, ⟨.or, [13, 16]⟩, ⟨.or, [1, 14]⟩, ⟨.or, [1, 4]⟩,
      ⟨.and, [6, 19]⟩, ⟨.and, [7, 18]⟩, ⟨.and, [8, 15]⟩, ⟨.and, [9, 17]⟩,
      ⟨.and, [11, 14]⟩, ⟨.or, [20, 21]⟩, ⟨.or, [22, 23]⟩, ⟨.or, [25, 26]⟩,
      ⟨.or, [24, 27]⟩], 28⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
    decide +kernel
  · decide +kernel
  · decide +kernel

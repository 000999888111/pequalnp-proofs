import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64744 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18324674 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [6, 7]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [8, 11]⟩,
      ⟨.and, [0, 6]⟩, ⟨.and, [1, 10]⟩, ⟨.and, [2, 11]⟩, ⟨.and, [3, 13]⟩,
      ⟨.and, [4, 12]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [19, 16]⟩, ⟨.or, [20, 17]⟩,
      ⟨.or, [21, 18]⟩], 22⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
    decide +kernel
  · decide +kernel
  · decide +kernel

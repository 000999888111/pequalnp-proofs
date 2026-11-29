import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64920 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18332769 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [4, 8]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [1, 6]⟩,
      ⟨.or, [5, 13]⟩, ⟨.or, [7, 12]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [15, 16]⟩,
      ⟨.or, [14, 17]⟩], 18⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
    decide +kernel
  · decide +kernel
  · decide +kernel

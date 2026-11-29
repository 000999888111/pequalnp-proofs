import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_63956 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17144996 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [5, 6]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [8, 10]⟩,
      ⟨.and, [0, 7]⟩, ⟨.and, [1, 11]⟩, ⟨.and, [2, 12]⟩, ⟨.and, [3, 13]⟩,
      ⟨.and, [4, 9]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [19, 16]⟩, ⟨.or, [20, 17]⟩,
      ⟨.or, [21, 18]⟩], 22⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
    decide +kernel
  · decide +kernel
  · decide +kernel

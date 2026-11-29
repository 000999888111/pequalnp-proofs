import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_68692 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 46964243935 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [0, 1]⟩, ⟨.or, [2, 12]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [0, 14]⟩,
      ⟨.or, [1, 14]⟩, ⟨.or, [3, 13]⟩, ⟨.or, [4, 13]⟩, ⟨.or, [13, 14]⟩,
      ⟨.and, [6, 19]⟩, ⟨.and, [8, 18]⟩, ⟨.and, [9, 15]⟩, ⟨.and, [10, 17]⟩,
      ⟨.and, [11, 16]⟩, ⟨.or, [7, 20]⟩, ⟨.or, [25, 21]⟩, ⟨.or, [26, 22]⟩,
      ⟨.or, [27, 23]⟩, ⟨.or, [28, 24]⟩], 29⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
    decide +kernel
  · decide +kernel
  · decide +kernel

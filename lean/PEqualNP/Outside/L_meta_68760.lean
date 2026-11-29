import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_68760 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 42270314508 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [6, 8]⟩, ⟨.or, [7, 12]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [9, 10]⟩,
      ⟨.or, [10, 13]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [12, 15]⟩, ⟨.and, [0, 14]⟩,
      ⟨.and, [2, 18]⟩, ⟨.and, [3, 11]⟩, ⟨.and, [4, 16]⟩, ⟨.and, [5, 17]⟩,
      ⟨.or, [19, 20]⟩, ⟨.or, [24, 21]⟩, ⟨.or, [25, 22]⟩, ⟨.or, [26, 23]⟩], 27⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
    decide +kernel
  · decide +kernel
  · decide +kernel

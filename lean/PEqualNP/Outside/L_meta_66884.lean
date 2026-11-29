import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_66884 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 11496367374 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [7, 9]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [8, 12]⟩,
      ⟨.or, [9, 11]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [13, 16]⟩, ⟨.and, [0, 15]⟩,
      ⟨.and, [1, 14]⟩, ⟨.and, [2, 12]⟩, ⟨.and, [3, 17]⟩, ⟨.and, [4, 18]⟩,
      ⟨.and, [5, 12]⟩, ⟨.or, [19, 20]⟩, ⟨.or, [25, 21]⟩, ⟨.or, [26, 22]⟩,
      ⟨.or, [27, 23]⟩, ⟨.or, [28, 24]⟩], 29⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
    decide +kernel
  · decide +kernel
  · decide +kernel

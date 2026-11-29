import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64464 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18287649 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [3, 5]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [2, 12]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [2, 14]⟩, ⟨.or, [7, 15]⟩, ⟨.or, [8, 16]⟩, ⟨.and, [10, 17]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [18, 19]⟩], 20⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

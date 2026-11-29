import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_67670 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 24378522579 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [6, 9]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [7, 13]⟩, ⟨.or, [8, 14]⟩, ⟨.or, [8, 13]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [6, 17]⟩, ⟨.or, [8, 17]⟩, ⟨.and, [0, 18]⟩, ⟨.and, [1, 15]⟩, ⟨.and, [2, 14]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [4, 16]⟩, ⟨.and, [5, 19]⟩, ⟨.or, [20, 21]⟩, ⟨.or, [26, 22]⟩, ⟨.or, [27, 23]⟩, ⟨.or, [28, 24]⟩, ⟨.or, [29, 25]⟩], 30⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

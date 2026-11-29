import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_67012 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 63839538672 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [10, 11]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [9, 13]⟩, ⟨.or, [8, 14]⟩, ⟨.or, [7, 12]⟩, ⟨.or, [14, 16]⟩, ⟨.or, [6, 16]⟩, ⟨.or, [8, 18]⟩, ⟨.and, [0, 12]⟩, ⟨.and, [1, 19]⟩, ⟨.and, [2, 11]⟩, ⟨.and, [3, 9]⟩, ⟨.and, [4, 15]⟩, ⟨.and, [5, 17]⟩, ⟨.or, [20, 21]⟩, ⟨.or, [26, 22]⟩, ⟨.or, [27, 23]⟩, ⟨.or, [28, 24]⟩, ⟨.or, [29, 25]⟩], 30⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

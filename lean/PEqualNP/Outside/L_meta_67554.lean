import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_67554 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 9566867956 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [6, 8]⟩, ⟨.or, [7, 12]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [8, 14]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [8, 16]⟩, ⟨.or, [14, 16]⟩, ⟨.or, [9, 12]⟩, ⟨.or, [11, 19]⟩, ⟨.and, [0, 17]⟩, ⟨.and, [1, 13]⟩, ⟨.and, [2, 20]⟩, ⟨.and, [3, 15]⟩, ⟨.and, [4, 18]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [21, 22]⟩, ⟨.or, [27, 23]⟩, ⟨.or, [28, 24]⟩, ⟨.or, [29, 25]⟩, ⟨.or, [30, 26]⟩], 31⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

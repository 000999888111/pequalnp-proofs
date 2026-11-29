import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_67906 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 39045500704 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [10, 11]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [8, 11]⟩, ⟨.or, [6, 13]⟩, ⟨.or, [8, 15]⟩, ⟨.or, [8, 12]⟩, ⟨.or, [9, 17]⟩, ⟨.and, [0, 11]⟩, ⟨.and, [1, 18]⟩, ⟨.and, [2, 12]⟩, ⟨.and, [3, 13]⟩, ⟨.and, [4, 16]⟩, ⟨.and, [5, 14]⟩, ⟨.or, [19, 20]⟩, ⟨.or, [25, 21]⟩, ⟨.or, [26, 22]⟩, ⟨.or, [27, 23]⟩, ⟨.or, [28, 24]⟩], 29⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

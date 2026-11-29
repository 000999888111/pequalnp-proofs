import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_68824 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 12398057740 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [8, 9]⟩, ⟨.or, [8, 11]⟩, ⟨.or, [7, 11]⟩, ⟨.or, [10, 13]⟩, ⟨.or, [6, 15]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [15, 17]⟩, ⟨.or, [6, 17]⟩, ⟨.and, [0, 12]⟩, ⟨.and, [1, 13]⟩, ⟨.and, [2, 16]⟩, ⟨.and, [3, 18]⟩, ⟨.and, [4, 14]⟩, ⟨.and, [5, 19]⟩, ⟨.or, [20, 21]⟩, ⟨.or, [26, 22]⟩, ⟨.or, [27, 23]⟩, ⟨.or, [28, 24]⟩, ⟨.or, [29, 25]⟩], 30⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

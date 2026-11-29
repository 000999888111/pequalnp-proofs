import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_68388 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 14639144930 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [7, 11]⟩, ⟨.or, [6, 12]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [8, 15]⟩, ⟨.or, [6, 14]⟩, ⟨.or, [10, 17]⟩, ⟨.and, [0, 12]⟩, ⟨.and, [2, 18]⟩, ⟨.and, [3, 13]⟩, ⟨.and, [4, 14]⟩, ⟨.and, [5, 16]⟩, ⟨.or, [1, 19]⟩, ⟨.or, [24, 20]⟩, ⟨.or, [25, 21]⟩, ⟨.or, [26, 22]⟩, ⟨.or, [27, 23]⟩], 28⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

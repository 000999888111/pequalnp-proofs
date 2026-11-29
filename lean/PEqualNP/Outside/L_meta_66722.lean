import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_66722 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 43709375181 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [7, 10]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [8, 14]⟩, ⟨.or, [7, 14]⟩, ⟨.or, [13, 15]⟩, ⟨.and, [0, 15]⟩, ⟨.and, [1, 16]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [3, 12]⟩, ⟨.and, [4, 17]⟩, ⟨.and, [5, 13]⟩, ⟨.or, [18, 19]⟩, ⟨.or, [24, 20]⟩, ⟨.or, [25, 21]⟩, ⟨.or, [26, 22]⟩, ⟨.or, [27, 23]⟩], 28⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

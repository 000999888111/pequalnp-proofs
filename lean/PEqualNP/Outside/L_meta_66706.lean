import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_66706 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 21717813340 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [6, 11]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [9, 13]⟩, ⟨.or, [7, 14]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [9, 16]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [11, 18]⟩, ⟨.and, [0, 14]⟩, ⟨.and, [1, 12]⟩, ⟨.and, [2, 19]⟩, ⟨.and, [3, 15]⟩, ⟨.and, [4, 17]⟩, ⟨.and, [5, 13]⟩, ⟨.or, [20, 21]⟩, ⟨.or, [26, 22]⟩, ⟨.or, [27, 23]⟩, ⟨.or, [28, 24]⟩, ⟨.or, [29, 25]⟩], 30⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

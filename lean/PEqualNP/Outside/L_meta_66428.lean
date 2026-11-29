import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_66428 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 50499508667 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [7, 11]⟩, ⟨.or, [8, 12]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [10, 14]⟩, ⟨.or, [9, 12]⟩, ⟨.or, [14, 16]⟩, ⟨.or, [6, 16]⟩, ⟨.or, [10, 18]⟩, ⟨.and, [0, 19]⟩, ⟨.and, [1, 13]⟩, ⟨.and, [2, 15]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [5, 17]⟩, ⟨.or, [20, 21]⟩, ⟨.or, [25, 22]⟩, ⟨.or, [26, 23]⟩, ⟨.or, [27, 24]⟩], 28⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

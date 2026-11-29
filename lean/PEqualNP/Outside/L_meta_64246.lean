import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64246 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18159780 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [4, 7]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [3, 12]⟩, ⟨.or, [0, 12]⟩, ⟨.or, [1, 14]⟩, ⟨.or, [9, 15]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [10, 16]⟩, ⟨.and, [13, 11]⟩, ⟨.or, [17, 18]⟩, ⟨.or, [20, 19]⟩], 21⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

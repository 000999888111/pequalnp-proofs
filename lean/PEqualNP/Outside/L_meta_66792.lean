import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_66792 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 20342143913 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [7, 10]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [6, 13]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [6, 15]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [15, 18]⟩, ⟨.or, [9, 14]⟩, ⟨.or, [18, 20]⟩, ⟨.and, [0, 16]⟩, ⟨.and, [1, 17]⟩, ⟨.and, [2, 14]⟩, ⟨.and, [3, 21]⟩, ⟨.and, [4, 19]⟩, ⟨.and, [5, 12]⟩, ⟨.or, [22, 23]⟩, ⟨.or, [28, 24]⟩, ⟨.or, [29, 25]⟩, ⟨.or, [30, 26]⟩, ⟨.or, [31, 27]⟩], 32⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

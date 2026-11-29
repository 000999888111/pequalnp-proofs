import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_67726 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 8677789383 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [2, 5]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [7, 13]⟩, ⟨.or, [9, 14]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [9, 16]⟩, ⟨.or, [10, 17]⟩, ⟨.or, [11, 18]⟩, ⟨.and, [0, 14]⟩, ⟨.and, [1, 19]⟩, ⟨.and, [12, 9]⟩, ⟨.and, [3, 15]⟩, ⟨.and, [4, 13]⟩, ⟨.or, [20, 21]⟩, ⟨.or, [25, 22]⟩, ⟨.or, [26, 23]⟩, ⟨.or, [27, 24]⟩], 28⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

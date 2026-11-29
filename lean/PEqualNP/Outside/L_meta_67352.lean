import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_67352 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 20408606630 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [7, 8]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [8, 14]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [10, 17]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [11, 19]⟩, ⟨.and, [0, 13]⟩, ⟨.and, [1, 15]⟩, ⟨.and, [2, 20]⟩, ⟨.and, [3, 16]⟩, ⟨.and, [5, 18]⟩, ⟨.or, [21, 22]⟩, ⟨.or, [26, 23]⟩, ⟨.or, [27, 24]⟩, ⟨.or, [28, 25]⟩], 29⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

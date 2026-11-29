import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_67300 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 5760582255 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [6, 9]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [10, 14]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [10, 17]⟩, ⟨.or, [14, 17]⟩, ⟨.or, [13, 19]⟩, ⟨.and, [0, 20]⟩, ⟨.and, [1, 12]⟩, ⟨.and, [2, 18]⟩, ⟨.and, [3, 15]⟩, ⟨.and, [4, 16]⟩, ⟨.and, [5, 13]⟩, ⟨.or, [21, 22]⟩, ⟨.or, [27, 23]⟩, ⟨.or, [28, 24]⟩, ⟨.or, [29, 25]⟩, ⟨.or, [30, 26]⟩], 31⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

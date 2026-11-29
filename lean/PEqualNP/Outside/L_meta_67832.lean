import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_67832 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 53801565916 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [7, 8]⟩, ⟨.or, [7, 11]⟩, ⟨.or, [10, 13]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [9, 18]⟩, ⟨.or, [11, 18]⟩, ⟨.and, [0, 19]⟩, ⟨.and, [1, 16]⟩, ⟨.and, [2, 17]⟩, ⟨.and, [3, 20]⟩, ⟨.and, [4, 12]⟩, ⟨.and, [5, 14]⟩, ⟨.or, [21, 22]⟩, ⟨.or, [27, 23]⟩, ⟨.or, [28, 24]⟩, ⟨.or, [29, 25]⟩, ⟨.or, [30, 26]⟩], 31⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

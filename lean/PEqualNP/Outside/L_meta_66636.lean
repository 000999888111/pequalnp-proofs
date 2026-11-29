import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_66636 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 67325361739 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [1, 3]⟩, ⟨.or, [8, 11]⟩, ⟨.or, [9, 13]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [7, 16]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [7, 15]⟩, ⟨.or, [14, 19]⟩, ⟨.or, [6, 19]⟩, ⟨.or, [13, 21]⟩, ⟨.and, [0, 17]⟩, ⟨.and, [12, 18]⟩, ⟨.and, [2, 22]⟩, ⟨.and, [4, 14]⟩, ⟨.and, [5, 20]⟩, ⟨.or, [23, 24]⟩, ⟨.or, [28, 25]⟩, ⟨.or, [29, 26]⟩, ⟨.or, [30, 27]⟩], 31⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

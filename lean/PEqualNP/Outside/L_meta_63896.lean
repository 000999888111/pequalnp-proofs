import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_63896 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17079490 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [6, 7]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [1, 10]⟩, ⟨.and, [2, 11]⟩, ⟨.and, [3, 12]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [18, 15]⟩, ⟨.or, [19, 16]⟩, ⟨.or, [20, 17]⟩], 21⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

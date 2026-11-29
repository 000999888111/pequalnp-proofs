import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_68784 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 23116368923 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [10, 11]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [8, 14]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [7, 14]⟩, ⟨.or, [9, 17]⟩, ⟨.or, [8, 12]⟩, ⟨.or, [9, 19]⟩, ⟨.and, [0, 18]⟩, ⟨.and, [1, 12]⟩, ⟨.and, [2, 20]⟩, ⟨.and, [3, 16]⟩, ⟨.and, [4, 13]⟩, ⟨.and, [5, 15]⟩, ⟨.or, [21, 22]⟩, ⟨.or, [27, 23]⟩, ⟨.or, [28, 24]⟩, ⟨.or, [29, 25]⟩, ⟨.or, [30, 26]⟩], 31⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

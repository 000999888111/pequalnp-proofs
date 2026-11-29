import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_65476 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20356161 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [5, 6]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [8, 13]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [2, 11]⟩, ⟨.and, [3, 14]⟩, ⟨.and, [4, 12]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [20, 17]⟩, ⟨.or, [21, 18]⟩, ⟨.or, [22, 19]⟩], 23⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

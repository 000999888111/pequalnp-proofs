import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_63062 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11771105 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [1, 2]⟩, ⟨.or, [3, 10]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [7, 12]⟩, ⟨.or, [8, 12]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [11, 13]⟩, ⟨.and, [4, 14]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [18, 17]⟩], 19⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

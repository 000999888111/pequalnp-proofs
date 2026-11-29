import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64268 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18160804 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [5, 7]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [1, 10]⟩, ⟨.and, [2, 11]⟩, ⟨.and, [3, 12]⟩, ⟨.and, [4, 13]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [19, 16]⟩, ⟨.or, [20, 17]⟩, ⟨.or, [21, 18]⟩], 22⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

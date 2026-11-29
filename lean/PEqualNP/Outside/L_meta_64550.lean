import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64550 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18293923 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [4, 7]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [0, 12]⟩, ⟨.or, [2, 12]⟩, ⟨.or, [1, 12]⟩, ⟨.or, [9, 15]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [8, 17]⟩, ⟨.and, [10, 16]⟩, ⟨.and, [13, 11]⟩, ⟨.and, [14, 18]⟩, ⟨.or, [19, 20]⟩, ⟨.or, [22, 21]⟩], 23⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

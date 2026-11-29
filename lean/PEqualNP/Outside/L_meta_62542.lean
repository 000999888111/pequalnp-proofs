import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_62542 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9639009 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [3, 5]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [0, 12]⟩, ⟨.or, [4, 14]⟩, ⟨.and, [10, 15]⟩, ⟨.and, [13, 11]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [16, 17]⟩, ⟨.or, [19, 18]⟩], 20⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_63176 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12950593 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [2, 4]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [0, 12]⟩, ⟨.or, [1, 12]⟩, ⟨.and, [13, 5]⟩, ⟨.and, [14, 6]⟩, ⟨.and, [10, 7]⟩, ⟨.and, [11, 8]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [19, 17]⟩, ⟨.or, [20, 18]⟩], 21⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

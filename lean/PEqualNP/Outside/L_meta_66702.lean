import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_66702 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 46732996804 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [6, 7]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [9, 12]⟩, ⟨.or, [8, 14]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [0, 8]⟩, ⟨.and, [1, 12]⟩, ⟨.and, [2, 15]⟩, ⟨.and, [3, 11]⟩, ⟨.and, [4, 13]⟩, ⟨.and, [5, 16]⟩, ⟨.or, [17, 18]⟩, ⟨.or, [23, 19]⟩, ⟨.or, [24, 20]⟩, ⟨.or, [25, 21]⟩, ⟨.or, [26, 22]⟩], 27⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

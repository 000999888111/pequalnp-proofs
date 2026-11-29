import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_66902 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 21231567179 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [6, 7]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [9, 12]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [15, 0]⟩, ⟨.and, [13, 1]⟩, ⟨.and, [11, 3]⟩, ⟨.and, [17, 4]⟩, ⟨.and, [16, 5]⟩, ⟨.or, [18, 19]⟩, ⟨.or, [23, 20]⟩, ⟨.or, [24, 21]⟩, ⟨.or, [25, 22]⟩], 26⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_68600 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 27992485920 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [7, 10]⟩, ⟨.or, [9, 12]⟩, ⟨.or, [8, 13]⟩, ⟨.or, [6, 12]⟩, ⟨.or, [8, 15]⟩, ⟨.or, [11, 16]⟩, ⟨.and, [0, 11]⟩, ⟨.and, [2, 17]⟩, ⟨.and, [3, 14]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [5, 13]⟩, ⟨.or, [18, 19]⟩, ⟨.or, [23, 20]⟩, ⟨.or, [24, 21]⟩, ⟨.or, [25, 22]⟩], 26⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

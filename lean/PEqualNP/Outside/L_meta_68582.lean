import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_68582 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 36967349076 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [3, 4]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [7, 11]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [7, 15]⟩, ⟨.or, [8, 16]⟩, ⟨.or, [10, 16]⟩, ⟨.or, [8, 15]⟩, ⟨.or, [11, 19]⟩, ⟨.and, [0, 13]⟩, ⟨.and, [1, 20]⟩, ⟨.and, [2, 17]⟩, ⟨.and, [12, 18]⟩, ⟨.and, [5, 14]⟩, ⟨.or, [21, 22]⟩, ⟨.or, [26, 23]⟩, ⟨.or, [27, 24]⟩, ⟨.or, [28, 25]⟩], 29⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

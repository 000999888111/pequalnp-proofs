import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_68556 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 61607824034 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [7, 11]⟩, ⟨.or, [9, 12]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [6, 15]⟩, ⟨.or, [11, 16]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [8, 18]⟩, ⟨.and, [0, 12]⟩, ⟨.and, [1, 13]⟩, ⟨.and, [2, 14]⟩, ⟨.and, [3, 19]⟩, ⟨.and, [4, 15]⟩, ⟨.and, [5, 17]⟩, ⟨.or, [20, 21]⟩, ⟨.or, [26, 22]⟩, ⟨.or, [27, 23]⟩, ⟨.or, [28, 24]⟩, ⟨.or, [29, 25]⟩], 30⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

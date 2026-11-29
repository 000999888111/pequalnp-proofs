import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_68512 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 67207430120 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [1, 2]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [8, 11]⟩, ⟨.or, [6, 14]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [14, 16]⟩, ⟨.or, [13, 18]⟩, ⟨.and, [0, 13]⟩, ⟨.and, [3, 17]⟩, ⟨.and, [4, 15]⟩, ⟨.and, [5, 19]⟩, ⟨.or, [12, 20]⟩, ⟨.or, [24, 21]⟩, ⟨.or, [25, 22]⟩, ⟨.or, [26, 23]⟩], 27⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

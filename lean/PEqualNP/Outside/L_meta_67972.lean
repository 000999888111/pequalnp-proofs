import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_67972 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 47523859704 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [9, 11]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [6, 12]⟩, ⟨.or, [8, 12]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [10, 16]⟩, ⟨.or, [11, 17]⟩, ⟨.and, [0, 13]⟩, ⟨.and, [1, 18]⟩, ⟨.and, [2, 9]⟩, ⟨.and, [3, 14]⟩, ⟨.and, [4, 10]⟩, ⟨.and, [5, 15]⟩, ⟨.or, [19, 20]⟩, ⟨.or, [25, 21]⟩, ⟨.or, [26, 22]⟩, ⟨.or, [27, 23]⟩, ⟨.or, [28, 24]⟩], 29⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

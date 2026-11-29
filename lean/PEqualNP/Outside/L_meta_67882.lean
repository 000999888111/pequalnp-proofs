import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_67882 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 52599622885 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [9, 11]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [9, 14]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [11, 17]⟩, ⟨.and, [0, 18]⟩, ⟨.and, [1, 15]⟩, ⟨.and, [2, 12]⟩, ⟨.and, [3, 16]⟩, ⟨.and, [5, 13]⟩, ⟨.or, [4, 19]⟩, ⟨.or, [24, 20]⟩, ⟨.or, [25, 21]⟩, ⟨.or, [26, 22]⟩, ⟨.or, [27, 23]⟩], 28⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

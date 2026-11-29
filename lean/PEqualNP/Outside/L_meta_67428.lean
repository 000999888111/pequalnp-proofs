import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_67428 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 39331776827 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [1, 5]⟩, ⟨.or, [8, 11]⟩, ⟨.or, [10, 13]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [8, 16]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [6, 18]⟩, ⟨.and, [0, 19]⟩, ⟨.and, [12, 13]⟩, ⟨.and, [2, 14]⟩, ⟨.and, [3, 17]⟩, ⟨.and, [4, 15]⟩, ⟨.or, [20, 21]⟩, ⟨.or, [25, 22]⟩, ⟨.or, [26, 23]⟩, ⟨.or, [27, 24]⟩], 28⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

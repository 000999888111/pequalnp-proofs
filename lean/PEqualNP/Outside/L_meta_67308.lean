import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_67308 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 38339825552 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [8, 9]⟩, ⟨.or, [7, 12]⟩, ⟨.or, [8, 11]⟩, ⟨.or, [10, 14]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [12, 17]⟩, ⟨.or, [7, 17]⟩, ⟨.and, [0, 10]⟩, ⟨.and, [1, 16]⟩, ⟨.and, [2, 15]⟩, ⟨.and, [3, 13]⟩, ⟨.and, [4, 18]⟩, ⟨.and, [5, 19]⟩, ⟨.or, [20, 21]⟩, ⟨.or, [26, 22]⟩, ⟨.or, [27, 23]⟩, ⟨.or, [28, 24]⟩, ⟨.or, [29, 25]⟩], 30⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

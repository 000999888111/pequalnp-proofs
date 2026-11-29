import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_67962 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 43938346217 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [9, 11]⟩, ⟨.or, [6, 12]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [6, 14]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [8, 15]⟩, ⟨.or, [9, 18]⟩, ⟨.and, [0, 13]⟩, ⟨.and, [1, 15]⟩, ⟨.and, [2, 19]⟩, ⟨.and, [3, 16]⟩, ⟨.and, [4, 17]⟩, ⟨.and, [5, 12]⟩, ⟨.or, [20, 21]⟩, ⟨.or, [26, 22]⟩, ⟨.or, [27, 23]⟩, ⟨.or, [28, 24]⟩, ⟨.or, [29, 25]⟩], 30⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

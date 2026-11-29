import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_66908 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 19933608385 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [8, 11]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [9, 14]⟩, ⟨.or, [11, 16]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [1, 15]⟩, ⟨.and, [2, 17]⟩, ⟨.and, [3, 9]⟩, ⟨.and, [4, 12]⟩, ⟨.and, [5, 13]⟩, ⟨.or, [18, 19]⟩, ⟨.or, [24, 20]⟩, ⟨.or, [25, 21]⟩, ⟨.or, [26, 22]⟩, ⟨.or, [27, 23]⟩], 28⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_65236 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19445063 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [6, 8]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [6, 13]⟩, ⟨.or, [8, 13]⟩, ⟨.and, [0, 14]⟩, ⟨.and, [1, 10]⟩, ⟨.and, [2, 15]⟩, ⟨.and, [3, 11]⟩, ⟨.and, [4, 12]⟩, ⟨.or, [16, 17]⟩, ⟨.or, [21, 18]⟩, ⟨.or, [22, 19]⟩, ⟨.or, [23, 20]⟩], 24⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

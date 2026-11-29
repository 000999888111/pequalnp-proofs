import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_66748 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 24159699028 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [1, 3]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [5, 11]⟩, ⟨.or, [0, 14]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [4, 16]⟩, ⟨.or, [14, 16]⟩, ⟨.or, [9, 18]⟩, ⟨.and, [6, 12]⟩, ⟨.and, [17, 15]⟩, ⟨.and, [13, 19]⟩, ⟨.or, [20, 21]⟩, ⟨.or, [23, 22]⟩], 24⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

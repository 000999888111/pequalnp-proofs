import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_65580 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20359495 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [1, 2]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [7, 12]⟩, ⟨.or, [9, 12]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [8, 15]⟩, ⟨.and, [0, 13]⟩, ⟨.and, [10, 11]⟩, ⟨.and, [3, 16]⟩, ⟨.and, [4, 14]⟩, ⟨.or, [17, 18]⟩, ⟨.or, [21, 19]⟩, ⟨.or, [22, 20]⟩], 23⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

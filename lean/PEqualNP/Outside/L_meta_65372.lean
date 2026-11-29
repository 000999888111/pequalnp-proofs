import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_65372 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19449359 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [0, 9]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [2, 11]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [10, 13]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [8, 15]⟩, ⟨.or, [7, 16]⟩, ⟨.or, [1, 17]⟩, ⟨.and, [12, 14]⟩, ⟨.and, [18, 10]⟩, ⟨.or, [19, 20]⟩], 21⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64984 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18333159 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [1, 2]⟩, ⟨.or, [3, 10]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [7, 13]⟩, ⟨.or, [8, 14]⟩, ⟨.and, [0, 14]⟩, ⟨.and, [11, 15]⟩, ⟨.and, [4, 12]⟩, ⟨.or, [16, 17]⟩, ⟨.or, [19, 18]⟩], 20⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

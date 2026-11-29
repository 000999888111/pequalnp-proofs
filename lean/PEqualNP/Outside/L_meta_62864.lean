import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_62864 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10787873 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [4, 5]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [7, 13]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [0, 15]⟩, ⟨.or, [1, 16]⟩, ⟨.and, [10, 17]⟩, ⟨.and, [14, 11]⟩, ⟨.or, [18, 19]⟩], 20⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

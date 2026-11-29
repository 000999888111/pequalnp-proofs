import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_65042 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18397347 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [3, 4]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [10, 14]⟩, ⟨.or, [8, 15]⟩, ⟨.and, [10, 9]⟩, ⟨.and, [11, 12]⟩, ⟨.and, [13, 16]⟩, ⟨.or, [17, 18]⟩, ⟨.or, [20, 19]⟩], 21⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

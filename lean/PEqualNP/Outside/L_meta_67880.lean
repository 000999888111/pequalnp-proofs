import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_67880 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 67741863200 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [6, 8]⟩, ⟨.or, [8, 11]⟩, ⟨.or, [10, 13]⟩, ⟨.or, [9, 13]⟩, ⟨.or, [7, 15]⟩, ⟨.and, [0, 11]⟩, ⟨.and, [1, 14]⟩, ⟨.and, [2, 15]⟩, ⟨.and, [3, 16]⟩, ⟨.and, [4, 12]⟩, ⟨.or, [5, 17]⟩, ⟨.or, [22, 18]⟩, ⟨.or, [23, 19]⟩, ⟨.or, [24, 20]⟩, ⟨.or, [25, 21]⟩], 26⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

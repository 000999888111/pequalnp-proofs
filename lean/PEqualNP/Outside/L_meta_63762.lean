import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_63762 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16229671 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [3, 4]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [1, 10]⟩, ⟨.or, [2, 12]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [11, 14]⟩, ⟨.and, [13, 8]⟩, ⟨.or, [5, 15]⟩, ⟨.or, [17, 16]⟩], 18⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

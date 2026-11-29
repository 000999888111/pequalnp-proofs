import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_73093 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658510 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [9, 2]⟩, ⟨.and, [10, 7]⟩, ⟨.or, [11, 5]⟩, ⟨.or, [10, 7]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [7, 12]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [16, 3]⟩, ⟨.or, [14, 1]⟩, ⟨.or, [17, 8]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [17, 20]⟩, ⟨.or, [21, 18]⟩, ⟨.or, [22, 0]⟩, ⟨.or, [19, 20]⟩, ⟨.and, [23, 24]⟩], 25⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

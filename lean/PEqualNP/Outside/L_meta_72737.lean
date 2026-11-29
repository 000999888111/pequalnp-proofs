import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_72737 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20561313 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.and, [6, 2]⟩, ⟨.or, [10, 7]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [11, 4]⟩, ⟨.or, [12, 1]⟩, ⟨.or, [13, 3]⟩, ⟨.or, [14, 9]⟩, ⟨.or, [15, 8]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [5, 18]⟩], 19⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

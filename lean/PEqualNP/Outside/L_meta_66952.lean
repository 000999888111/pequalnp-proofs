import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_66952 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 16945144207 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [0, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [6, 13]⟩, ⟨.or, [9, 15]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [11, 17]⟩, ⟨.and, [12, 16]⟩, ⟨.and, [1, 13]⟩, ⟨.and, [2, 14]⟩, ⟨.and, [4, 18]⟩, ⟨.or, [19, 20]⟩, ⟨.or, [23, 21]⟩, ⟨.or, [24, 22]⟩], 25⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

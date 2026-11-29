import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_66790 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 38590215370 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [7, 9]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [10, 14]⟩, ⟨.or, [11, 14]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [10, 17]⟩, ⟨.or, [11, 18]⟩, ⟨.and, [0, 12]⟩, ⟨.and, [1, 15]⟩, ⟨.and, [3, 13]⟩, ⟨.and, [4, 19]⟩, ⟨.and, [5, 16]⟩, ⟨.or, [2, 20]⟩, ⟨.or, [25, 21]⟩, ⟨.or, [26, 22]⟩, ⟨.or, [27, 23]⟩, ⟨.or, [28, 24]⟩], 29⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_66956 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 16143493829 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [6, 8]⟩, ⟨.or, [7, 11]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [8, 14]⟩, ⟨.or, [12, 15]⟩, ⟨.or, [6, 13]⟩, ⟨.or, [14, 17]⟩, ⟨.and, [0, 12]⟩, ⟨.and, [1, 18]⟩, ⟨.and, [2, 13]⟩, ⟨.and, [3, 15]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [5, 16]⟩, ⟨.or, [19, 20]⟩, ⟨.or, [25, 21]⟩, ⟨.or, [26, 22]⟩, ⟨.or, [27, 23]⟩, ⟨.or, [28, 24]⟩], 29⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

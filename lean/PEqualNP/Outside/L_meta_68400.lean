import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_68400 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 10841878941 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [1, 4]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [9, 13]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [14, 16]⟩, ⟨.or, [8, 16]⟩, ⟨.or, [9, 18]⟩, ⟨.and, [0, 19]⟩, ⟨.and, [12, 13]⟩, ⟨.and, [2, 17]⟩, ⟨.and, [3, 14]⟩, ⟨.and, [5, 15]⟩, ⟨.or, [20, 21]⟩, ⟨.or, [25, 22]⟩, ⟨.or, [26, 23]⟩, ⟨.or, [27, 24]⟩], 28⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

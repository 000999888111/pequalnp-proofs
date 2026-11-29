import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_67622 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 61611559139 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [0, 1]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [8, 13]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [7, 15]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [10, 18]⟩, ⟨.and, [12, 16]⟩, ⟨.and, [2, 14]⟩, ⟨.and, [3, 19]⟩, ⟨.and, [4, 13]⟩, ⟨.and, [5, 17]⟩, ⟨.or, [20, 21]⟩, ⟨.or, [25, 22]⟩, ⟨.or, [26, 23]⟩, ⟨.or, [27, 24]⟩], 28⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

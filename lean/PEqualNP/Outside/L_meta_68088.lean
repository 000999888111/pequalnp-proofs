import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_68088 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 44685360373 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [3, 5]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [3, 13]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [1, 15]⟩, ⟨.or, [0, 15]⟩, ⟨.or, [3, 17]⟩, ⟨.or, [4, 13]⟩, ⟨.or, [5, 19]⟩, ⟨.and, [16, 7]⟩, ⟨.and, [18, 8]⟩, ⟨.and, [12, 9]⟩, ⟨.and, [14, 10]⟩, ⟨.and, [20, 11]⟩, ⟨.or, [6, 21]⟩, ⟨.or, [26, 22]⟩, ⟨.or, [27, 23]⟩, ⟨.or, [28, 24]⟩, ⟨.or, [29, 25]⟩], 30⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

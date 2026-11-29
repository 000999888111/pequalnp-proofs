import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_67722 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 9938394685 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [6, 8]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [12, 17]⟩, ⟨.and, [18, 15]⟩, ⟨.and, [14, 1]⟩, ⟨.and, [19, 3]⟩, ⟨.and, [10, 4]⟩, ⟨.and, [16, 5]⟩, ⟨.or, [20, 21]⟩, ⟨.or, [25, 22]⟩, ⟨.or, [26, 23]⟩, ⟨.or, [27, 24]⟩], 28⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

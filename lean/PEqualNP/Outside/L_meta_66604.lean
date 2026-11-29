import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_66604 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 7430355792 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [9, 11]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [7, 13]⟩, ⟨.or, [11, 14]⟩, ⟨.or, [12, 15]⟩, ⟨.and, [10, 0]⟩, ⟨.and, [19, 1]⟩, ⟨.and, [18, 2]⟩, ⟨.and, [13, 3]⟩, ⟨.and, [17, 4]⟩, ⟨.and, [16, 5]⟩, ⟨.or, [20, 21]⟩, ⟨.or, [26, 22]⟩, ⟨.or, [27, 23]⟩, ⟨.or, [28, 24]⟩, ⟨.or, [29, 25]⟩], 30⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

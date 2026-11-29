import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_66600 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 64383576644 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [6, 11]⟩, ⟨.or, [9, 12]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [7, 12]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [8, 11]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [13, 16]⟩, ⟨.or, [14, 17]⟩, ⟨.and, [8, 0]⟩, ⟨.and, [13, 1]⟩, ⟨.and, [20, 2]⟩, ⟨.and, [15, 3]⟩, ⟨.and, [19, 4]⟩, ⟨.and, [18, 5]⟩, ⟨.or, [21, 22]⟩, ⟨.or, [27, 23]⟩, ⟨.or, [28, 24]⟩, ⟨.or, [29, 25]⟩, ⟨.or, [30, 26]⟩], 31⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

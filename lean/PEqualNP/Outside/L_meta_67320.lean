import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_67320 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 51483280388 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [9, 11]⟩, ⟨.or, [6, 12]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [12, 15]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [8, 0]⟩, ⟨.and, [10, 1]⟩, ⟨.and, [9, 2]⟩, ⟨.and, [13, 3]⟩, ⟨.and, [16, 4]⟩, ⟨.and, [17, 5]⟩, ⟨.or, [18, 19]⟩, ⟨.or, [24, 20]⟩, ⟨.or, [25, 21]⟩, ⟨.or, [26, 22]⟩, ⟨.or, [27, 23]⟩], 28⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

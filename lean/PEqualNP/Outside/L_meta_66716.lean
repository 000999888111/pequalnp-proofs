import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_66716 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 653341883 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [7, 10]⟩, ⟨.or, [6, 12]⟩, ⟨.or, [8, 11]⟩, ⟨.or, [7, 14]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [13, 17]⟩, ⟨.or, [14, 16]⟩, ⟨.and, [18, 0]⟩, ⟨.and, [12, 1]⟩, ⟨.and, [13, 2]⟩, ⟨.and, [19, 3]⟩, ⟨.and, [15, 4]⟩, ⟨.or, [20, 21]⟩, ⟨.or, [25, 22]⟩, ⟨.or, [26, 23]⟩, ⟨.or, [27, 24]⟩], 28⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

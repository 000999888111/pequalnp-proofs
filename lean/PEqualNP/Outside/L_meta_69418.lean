import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_69418 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 59119773016 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [9, 10]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [6, 14]⟩, ⟨.or, [11, 14]⟩, ⟨.or, [13, 16]⟩, ⟨.and, [0, 12]⟩, ⟨.and, [1, 15]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [3, 16]⟩, ⟨.and, [4, 13]⟩, ⟨.and, [5, 17]⟩, ⟨.or, [18, 19]⟩, ⟨.or, [24, 20]⟩, ⟨.or, [25, 21]⟩, ⟨.or, [26, 22]⟩, ⟨.or, [27, 23]⟩], 28⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

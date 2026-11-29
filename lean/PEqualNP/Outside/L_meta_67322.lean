import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_67322 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 68104555043 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [9, 11]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [8, 15]⟩, ⟨.or, [6, 15]⟩, ⟨.or, [9, 17]⟩, ⟨.and, [0, 14]⟩, ⟨.and, [1, 12]⟩, ⟨.and, [2, 10]⟩, ⟨.and, [3, 16]⟩, ⟨.and, [4, 18]⟩, ⟨.or, [5, 19]⟩, ⟨.or, [24, 20]⟩, ⟨.or, [25, 21]⟩, ⟨.or, [26, 22]⟩, ⟨.or, [27, 23]⟩], 28⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

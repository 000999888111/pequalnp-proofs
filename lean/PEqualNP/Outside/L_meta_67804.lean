import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_67804 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 35221092295 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [2, 4]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [7, 13]⟩, ⟨.or, [10, 13]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [10, 16]⟩, ⟨.or, [11, 17]⟩, ⟨.or, [7, 15]⟩, ⟨.or, [9, 19]⟩, ⟨.and, [0, 14]⟩, ⟨.and, [1, 20]⟩, ⟨.and, [12, 18]⟩, ⟨.and, [3, 15]⟩, ⟨.and, [5, 11]⟩, ⟨.or, [21, 22]⟩, ⟨.or, [26, 23]⟩, ⟨.or, [27, 24]⟩, ⟨.or, [28, 25]⟩], 29⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_68422 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 9181231567 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [0, 3]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [11, 14]⟩, ⟨.or, [8, 15]⟩, ⟨.or, [8, 14]⟩, ⟨.or, [9, 17]⟩, ⟨.and, [12, 18]⟩, ⟨.and, [13, 16]⟩, ⟨.and, [4, 15]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [19, 20]⟩, ⟨.or, [23, 21]⟩, ⟨.or, [24, 22]⟩], 25⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_68710 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 34011527101 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [2, 4]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [8, 14]⟩, ⟨.or, [10, 15]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [16, 17]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [14, 19]⟩, ⟨.or, [8, 19]⟩, ⟨.or, [10, 21]⟩, ⟨.and, [0, 22]⟩, ⟨.and, [1, 16]⟩, ⟨.and, [12, 20]⟩, ⟨.and, [3, 17]⟩, ⟨.and, [5, 18]⟩, ⟨.or, [23, 24]⟩, ⟨.or, [28, 25]⟩, ⟨.or, [29, 26]⟩, ⟨.or, [30, 27]⟩], 31⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

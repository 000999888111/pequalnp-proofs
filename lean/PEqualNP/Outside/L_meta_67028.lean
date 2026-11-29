import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_67028 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 26 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 37367048052 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [7, 11]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [8, 13]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [10, 15]⟩, ⟨.or, [6, 16]⟩, ⟨.or, [12, 16]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [15, 19]⟩, ⟨.or, [13, 19]⟩, ⟨.and, [0, 14]⟩, ⟨.and, [1, 17]⟩, ⟨.and, [2, 18]⟩, ⟨.and, [3, 20]⟩, ⟨.and, [4, 21]⟩, ⟨.and, [5, 12]⟩, ⟨.or, [22, 23]⟩, ⟨.or, [28, 24]⟩, ⟨.or, [29, 25]⟩, ⟨.or, [30, 26]⟩, ⟨.or, [31, 27]⟩], 32⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

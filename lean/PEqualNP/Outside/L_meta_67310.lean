import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_67310 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 65162493111 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [6, 7]⟩, ⟨.or, [9, 12]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [7, 15]⟩, ⟨.or, [8, 15]⟩, ⟨.or, [12, 17]⟩, ⟨.or, [9, 17]⟩, ⟨.and, [0, 18]⟩, ⟨.and, [1, 16]⟩, ⟨.and, [2, 13]⟩, ⟨.and, [4, 14]⟩, ⟨.and, [5, 19]⟩, ⟨.or, [3, 20]⟩, ⟨.or, [25, 21]⟩, ⟨.or, [26, 22]⟩, ⟨.or, [27, 23]⟩, ⟨.or, [28, 24]⟩], 29⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

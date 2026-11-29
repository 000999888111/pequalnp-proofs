import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_66318 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 19491975612 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [7, 8]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [6, 14]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [8, 15]⟩, ⟨.or, [9, 18]⟩, ⟨.and, [0, 19]⟩, ⟨.and, [1, 12]⟩, ⟨.and, [3, 17]⟩, ⟨.and, [4, 13]⟩, ⟨.and, [5, 14]⟩, ⟨.or, [2, 20]⟩, ⟨.or, [25, 21]⟩, ⟨.or, [26, 22]⟩, ⟨.or, [27, 23]⟩, ⟨.or, [28, 24]⟩], 29⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

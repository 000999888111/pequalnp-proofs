import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_67392 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 60532646888 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [9, 11]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [12, 15]⟩, ⟨.or, [6, 15]⟩, ⟨.or, [9, 17]⟩, ⟨.and, [0, 12]⟩, ⟨.and, [1, 18]⟩, ⟨.and, [2, 16]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [4, 13]⟩, ⟨.and, [5, 14]⟩, ⟨.or, [19, 20]⟩, ⟨.or, [25, 21]⟩, ⟨.or, [26, 22]⟩, ⟨.or, [27, 23]⟩, ⟨.or, [28, 24]⟩], 29⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

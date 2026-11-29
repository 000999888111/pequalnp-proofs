import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_67422 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 54856901557 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [6, 8]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [9, 13]⟩, ⟨.or, [10, 14]⟩, ⟨.or, [11, 14]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [12, 17]⟩, ⟨.or, [6, 17]⟩, ⟨.or, [7, 19]⟩, ⟨.and, [0, 18]⟩, ⟨.and, [1, 14]⟩, ⟨.and, [2, 15]⟩, ⟨.and, [3, 16]⟩, ⟨.and, [4, 12]⟩, ⟨.and, [5, 20]⟩, ⟨.or, [21, 22]⟩, ⟨.or, [27, 23]⟩, ⟨.or, [28, 24]⟩, ⟨.or, [29, 25]⟩, ⟨.or, [30, 26]⟩], 31⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_68430 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 50480872125 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [9, 11]⟩, ⟨.or, [7, 12]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [8, 14]⟩, ⟨.or, [7, 15]⟩, ⟨.or, [13, 16]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [15, 18]⟩, ⟨.or, [14, 18]⟩, ⟨.and, [0, 19]⟩, ⟨.and, [1, 13]⟩, ⟨.and, [2, 16]⟩, ⟨.and, [3, 20]⟩, ⟨.and, [5, 17]⟩, ⟨.or, [21, 22]⟩, ⟨.or, [26, 23]⟩, ⟨.or, [27, 24]⟩, ⟨.or, [28, 25]⟩], 29⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

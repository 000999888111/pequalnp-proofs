import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_66806 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 67494728071 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [2, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [0, 12]⟩, ⟨.or, [3, 13]⟩, ⟨.or, [5, 12]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [14, 17]⟩, ⟨.and, [16, 6]⟩, ⟨.and, [21, 7]⟩, ⟨.and, [20, 8]⟩, ⟨.and, [18, 9]⟩, ⟨.and, [15, 19]⟩, ⟨.or, [22, 23]⟩, ⟨.or, [27, 24]⟩, ⟨.or, [28, 25]⟩, ⟨.or, [29, 26]⟩], 30⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

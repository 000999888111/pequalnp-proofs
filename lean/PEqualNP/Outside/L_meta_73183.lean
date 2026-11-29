import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_73183 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22661611 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [4, 8]⟩, ⟨.or, [10, 2]⟩, ⟨.or, [10, 3]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [11, 7]⟩, ⟨.and, [14, 12]⟩, ⟨.or, [15, 9]⟩, ⟨.or, [7, 13]⟩, ⟨.and, [12, 5]⟩, ⟨.or, [18, 16]⟩, ⟨.or, [12, 5]⟩, ⟨.or, [19, 1]⟩, ⟨.or, [20, 6]⟩, ⟨.or, [21, 6]⟩, ⟨.and, [17, 23]⟩, ⟨.or, [21, 0]⟩, ⟨.and, [22, 25]⟩, ⟨.or, [24, 26]⟩], 27⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

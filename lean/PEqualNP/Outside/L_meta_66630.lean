import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_66630 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 54952137962 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [1, 5]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [3, 13]⟩, ⟨.or, [4, 15]⟩, ⟨.or, [5, 16]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [18, 6]⟩, ⟨.and, [20, 7]⟩, ⟨.and, [17, 9]⟩, ⟨.and, [15, 10]⟩, ⟨.and, [19, 11]⟩, ⟨.or, [21, 22]⟩, ⟨.or, [26, 23]⟩, ⟨.or, [27, 24]⟩, ⟨.or, [28, 25]⟩], 29⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_68640 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 20379844961 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [6, 11]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [11, 15]⟩, ⟨.or, [10, 16]⟩, ⟨.or, [7, 16]⟩, ⟨.or, [17, 18]⟩, ⟨.and, [0, 12]⟩, ⟨.and, [1, 13]⟩, ⟨.and, [2, 17]⟩, ⟨.and, [3, 18]⟩, ⟨.and, [4, 19]⟩, ⟨.and, [5, 14]⟩, ⟨.or, [20, 21]⟩, ⟨.or, [26, 22]⟩, ⟨.or, [27, 23]⟩, ⟨.or, [28, 24]⟩, ⟨.or, [29, 25]⟩], 30⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

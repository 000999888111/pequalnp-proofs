import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_67780 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 27 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 38217545707 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [6, 7]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [9, 13]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [11, 15]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [12, 17]⟩, ⟨.or, [9, 18]⟩, ⟨.or, [9, 17]⟩, ⟨.or, [11, 20]⟩, ⟨.and, [0, 14]⟩, ⟨.and, [1, 19]⟩, ⟨.and, [2, 18]⟩, ⟨.and, [3, 21]⟩, ⟨.and, [4, 16]⟩, ⟨.and, [5, 13]⟩, ⟨.or, [22, 23]⟩, ⟨.or, [28, 24]⟩, ⟨.or, [29, 25]⟩, ⟨.or, [30, 26]⟩, ⟨.or, [31, 27]⟩], 32⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

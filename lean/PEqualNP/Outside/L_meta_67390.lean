import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_67390 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 7092790166 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [2, 3]⟩, ⟨.or, [0, 12]⟩, ⟨.or, [4, 12]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [2, 15]⟩, ⟨.or, [4, 16]⟩, ⟨.or, [5, 17]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [18, 19]⟩, ⟨.and, [1, 9]⟩, ⟨.and, [13, 10]⟩, ⟨.and, [14, 11]⟩, ⟨.or, [20, 21]⟩, ⟨.or, [24, 22]⟩, ⟨.or, [25, 23]⟩], 26⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

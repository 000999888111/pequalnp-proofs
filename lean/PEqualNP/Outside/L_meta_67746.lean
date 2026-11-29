import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_67746 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 29392539687 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [6, 7]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [6, 14]⟩, ⟨.or, [8, 11]⟩, ⟨.or, [8, 13]⟩, ⟨.or, [9, 13]⟩, ⟨.or, [12, 16]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [19, 0]⟩, ⟨.and, [15, 2]⟩, ⟨.and, [20, 3]⟩, ⟨.and, [17, 4]⟩, ⟨.and, [18, 5]⟩, ⟨.or, [21, 22]⟩, ⟨.or, [26, 23]⟩, ⟨.or, [27, 24]⟩, ⟨.or, [28, 25]⟩], 29⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

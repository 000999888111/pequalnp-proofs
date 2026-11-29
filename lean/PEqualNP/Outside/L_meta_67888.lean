import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_67888 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 1725149768 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [6, 9]⟩, ⟨.or, [7, 11]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [8, 13]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [11, 14]⟩, ⟨.or, [13, 16]⟩, ⟨.and, [9, 0]⟩, ⟨.and, [12, 1]⟩, ⟨.and, [18, 2]⟩, ⟨.and, [17, 3]⟩, ⟨.and, [15, 4]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [19, 20]⟩, ⟨.or, [25, 21]⟩, ⟨.or, [26, 22]⟩, ⟨.or, [27, 23]⟩, ⟨.or, [28, 24]⟩], 29⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

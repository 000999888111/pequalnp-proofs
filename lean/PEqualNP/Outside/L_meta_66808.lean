import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_66808 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 36007396216 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [2, 11]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [7, 14]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [9, 16]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [16, 18]⟩, ⟨.or, [14, 18]⟩, ⟨.or, [11, 20]⟩, ⟨.or, [9, 21]⟩, ⟨.and, [17, 15]⟩, ⟨.and, [19, 12]⟩, ⟨.and, [13, 22]⟩, ⟨.or, [23, 24]⟩, ⟨.or, [26, 25]⟩], 27⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

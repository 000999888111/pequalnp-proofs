import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_67908 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 27314834392 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [9, 10]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [6, 12]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [8, 12]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [11, 16]⟩, ⟨.or, [15, 18]⟩, ⟨.and, [12, 0]⟩, ⟨.and, [20, 1]⟩, ⟨.and, [19, 2]⟩, ⟨.and, [13, 3]⟩, ⟨.and, [17, 4]⟩, ⟨.and, [14, 5]⟩, ⟨.or, [21, 22]⟩, ⟨.or, [27, 23]⟩, ⟨.or, [28, 24]⟩, ⟨.or, [29, 25]⟩, ⟨.or, [30, 26]⟩], 31⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

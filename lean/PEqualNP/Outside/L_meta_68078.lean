import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_68078 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 3552076457 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [6, 7]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [6, 14]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [15, 0]⟩, ⟨.and, [16, 1]⟩, ⟨.and, [13, 2]⟩, ⟨.and, [18, 3]⟩, ⟨.and, [17, 4]⟩, ⟨.and, [12, 5]⟩, ⟨.or, [19, 20]⟩, ⟨.or, [25, 21]⟩, ⟨.or, [26, 22]⟩, ⟨.or, [27, 23]⟩, ⟨.or, [28, 24]⟩], 29⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

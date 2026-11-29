import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_68922 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 48079773023 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [2, 3]⟩, ⟨.or, [4, 12]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [11, 14]⟩, ⟨.or, [8, 15]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [11, 17]⟩, ⟨.or, [14, 17]⟩, ⟨.or, [7, 19]⟩, ⟨.and, [0, 20]⟩, ⟨.and, [1, 16]⟩, ⟨.and, [13, 15]⟩, ⟨.and, [5, 18]⟩, ⟨.or, [21, 22]⟩, ⟨.or, [25, 23]⟩, ⟨.or, [26, 24]⟩], 27⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

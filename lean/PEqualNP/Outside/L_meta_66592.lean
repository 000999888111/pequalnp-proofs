import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_66592 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 68013695198 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [7, 9]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [8, 13]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [12, 17]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [18, 0]⟩, ⟨.and, [16, 1]⟩, ⟨.and, [14, 2]⟩, ⟨.and, [19, 3]⟩, ⟨.and, [15, 4]⟩, ⟨.and, [20, 5]⟩, ⟨.or, [21, 22]⟩, ⟨.or, [27, 23]⟩, ⟨.or, [28, 24]⟩, ⟨.or, [29, 25]⟩, ⟨.or, [30, 26]⟩], 31⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

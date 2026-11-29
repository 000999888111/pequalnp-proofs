import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_68534 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 29319540271 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [0, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [1, 12]⟩, ⟨.or, [1, 13]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [18, 6]⟩, ⟨.and, [19, 7]⟩, ⟨.and, [12, 8]⟩, ⟨.and, [20, 9]⟩, ⟨.and, [17, 10]⟩, ⟨.and, [16, 11]⟩, ⟨.or, [21, 22]⟩, ⟨.or, [27, 23]⟩, ⟨.or, [28, 24]⟩, ⟨.or, [29, 25]⟩, ⟨.or, [30, 26]⟩], 31⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_67024 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 58561680548 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [0, 5]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [2, 12]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [15, 6]⟩, ⟨.and, [18, 7]⟩, ⟨.and, [16, 8]⟩, ⟨.and, [13, 10]⟩, ⟨.and, [17, 11]⟩, ⟨.or, [19, 20]⟩, ⟨.or, [24, 21]⟩, ⟨.or, [25, 22]⟩, ⟨.or, [26, 23]⟩], 27⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

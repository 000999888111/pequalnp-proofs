import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_67470 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 14348256266 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [1, 2]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [8, 13]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [9, 15]⟩, ⟨.or, [7, 15]⟩, ⟨.or, [10, 17]⟩, ⟨.and, [0, 13]⟩, ⟨.and, [12, 10]⟩, ⟨.and, [3, 14]⟩, ⟨.and, [4, 18]⟩, ⟨.and, [5, 16]⟩, ⟨.or, [19, 20]⟩, ⟨.or, [24, 21]⟩, ⟨.or, [25, 22]⟩, ⟨.or, [26, 23]⟩], 27⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

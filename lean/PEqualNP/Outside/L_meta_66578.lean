import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_66578 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 26247097318 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [3, 4]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [8, 13]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [11, 15]⟩, ⟨.or, [9, 16]⟩, ⟨.or, [6, 17]⟩, ⟨.and, [0, 16]⟩, ⟨.and, [1, 18]⟩, ⟨.and, [2, 17]⟩, ⟨.and, [12, 14]⟩, ⟨.and, [5, 13]⟩, ⟨.or, [19, 20]⟩, ⟨.or, [24, 21]⟩, ⟨.or, [25, 22]⟩, ⟨.or, [26, 23]⟩], 27⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

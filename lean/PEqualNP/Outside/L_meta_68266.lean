import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_68266 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 66451975798 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [0, 3]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [9, 14]⟩, ⟨.or, [6, 15]⟩, ⟨.or, [8, 16]⟩, ⟨.or, [7, 14]⟩, ⟨.or, [8, 18]⟩, ⟨.and, [12, 19]⟩, ⟨.and, [1, 16]⟩, ⟨.and, [2, 13]⟩, ⟨.and, [4, 15]⟩, ⟨.and, [5, 17]⟩, ⟨.or, [20, 21]⟩, ⟨.or, [25, 22]⟩, ⟨.or, [26, 23]⟩, ⟨.or, [27, 24]⟩], 28⟩, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

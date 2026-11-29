import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_67568 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 30568003418 (6 * i.val + j.val)) C) := by
  refine ⟨{ gates := [⟨.or, [9, 10]⟩, ⟨.or, [8, 12]⟩, ⟨.or, [7, 12]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [6, 13]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [17, 9]⟩, ⟨.or, [18, 11]⟩, ⟨.and, [0, 14]⟩, ⟨.and, [15, 16]⟩, ⟨.and, [2, 19]⟩, ⟨.and, [5, 13]⟩, ⟨.or, [20, 21]⟩, ⟨.or, [24, 22]⟩, ⟨.or, [25, 23]⟩, ⟨.or, [26, 3]⟩, ⟨.or, [27, 9]⟩], output := 28 }, ?_, by decide +kernel, by decide, by decide +kernel⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

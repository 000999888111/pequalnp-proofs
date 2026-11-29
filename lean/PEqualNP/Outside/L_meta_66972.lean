import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_66972 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 61767402718 (6 * i.val + j.val)) C) := by
  refine ⟨{ gates := [⟨.or, [0, 11]⟩, ⟨.or, [3, 9]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [10, 13]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [16, 12]⟩, ⟨.or, [4, 14]⟩, ⟨.or, [18, 15]⟩, ⟨.or, [12, 15]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [21, 14]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [23, 10]⟩, ⟨.and, [17, 19]⟩, ⟨.and, [20, 22]⟩, ⟨.and, [1, 24]⟩, ⟨.or, [25, 26]⟩, ⟨.or, [28, 27]⟩], output := 29 }, ?_, by decide +kernel, by decide, by decide +kernel⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

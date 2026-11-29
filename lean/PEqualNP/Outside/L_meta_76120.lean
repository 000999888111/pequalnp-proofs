import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_76120 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 57037719901 (6 * i.val + j.val)) C) := by
  refine ⟨{ gates := [⟨.or, [0, 3]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [4, 12]⟩, ⟨.or, [14, 13]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [2, 12]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [19, 13]⟩, ⟨.and, [15, 16]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [17, 9]⟩, ⟨.and, [18, 10]⟩, ⟨.and, [20, 11]⟩, ⟨.or, [21, 22]⟩, ⟨.or, [26, 23]⟩, ⟨.or, [27, 24]⟩, ⟨.or, [28, 25]⟩], output := 29 }, ?_, by decide +kernel, by decide, by decide +kernel⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

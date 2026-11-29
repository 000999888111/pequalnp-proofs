import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_73067 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658409 (5 * i.val + j.val)) C) := by
  refine ⟨{ gates := [⟨.or, [1, 2]⟩, ⟨.or, [3, 10]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [11, 6]⟩, ⟨.and, [12, 7]⟩, ⟨.and, [13, 8]⟩, ⟨.and, [14, 9]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [19, 17]⟩, ⟨.or, [20, 18]⟩, ⟨.or, [21, 5]⟩], output := 22 }, ?_, by decide +kernel, by decide, by decide +kernel⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

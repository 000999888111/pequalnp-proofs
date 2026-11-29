import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_67362 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 14496339471 (6 * i.val + j.val)) C) := by
  refine ⟨{ gates := [⟨.or, [6, 9]⟩, ⟨.or, [8, 12]⟩, ⟨.or, [7, 13]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [0, 14]⟩, ⟨.and, [1, 15]⟩, ⟨.and, [2, 12]⟩, ⟨.and, [3, 16]⟩, ⟨.and, [4, 11]⟩, ⟨.and, [5, 13]⟩, ⟨.or, [17, 18]⟩, ⟨.or, [23, 19]⟩, ⟨.or, [24, 20]⟩, ⟨.or, [25, 21]⟩, ⟨.or, [26, 22]⟩], output := 27 }, ?_, by decide +kernel, by decide, by decide +kernel⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

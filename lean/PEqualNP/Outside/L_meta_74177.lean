import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_74177 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26988015 (5 * i.val + j.val)) C) := by
  refine ⟨{ gates := [⟨.or, [0, 1]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [3, 10]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [4, 11]⟩, ⟨.and, [12, 6]⟩, ⟨.and, [13, 7]⟩, ⟨.and, [14, 8]⟩, ⟨.and, [15, 9]⟩, ⟨.or, [16, 17]⟩, ⟨.or, [20, 18]⟩, ⟨.or, [21, 19]⟩, ⟨.or, [22, 5]⟩], output := 23 }, ?_, by decide +kernel, by decide, by decide +kernel⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

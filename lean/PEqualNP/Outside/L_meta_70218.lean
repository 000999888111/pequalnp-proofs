import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_70218 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11803810 (5 * i.val + j.val)) C) := by
  refine ⟨{ gates := [⟨.or, [1, 2]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [12, 4]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [11, 5]⟩, ⟨.and, [13, 6]⟩, ⟨.and, [10, 7]⟩, ⟨.and, [14, 8]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [19, 17]⟩, ⟨.or, [20, 18]⟩], output := 21 }, ?_, by decide +kernel, by decide, by decide +kernel⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

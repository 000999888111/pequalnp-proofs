import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_70051 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9706721 (5 * i.val + j.val)) C) := by
  refine ⟨{ gates := [⟨.or, [1, 2]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [11, 10]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [12, 5]⟩, ⟨.and, [10, 13]⟩, ⟨.and, [14, 8]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [18, 17]⟩], output := 19 }, ?_, by decide +kernel, by decide, by decide +kernel⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

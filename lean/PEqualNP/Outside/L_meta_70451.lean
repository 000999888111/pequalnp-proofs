import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_70451 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16030951 (5 * i.val + j.val)) C) := by
  refine ⟨{ gates := [⟨.or, [6, 7]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [11, 2]⟩, ⟨.and, [3, 10]⟩, ⟨.and, [12, 8]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [15, 9]⟩, ⟨.not, [16]⟩], output := 17 }, ?_, by decide +kernel, by decide, by decide +kernel⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

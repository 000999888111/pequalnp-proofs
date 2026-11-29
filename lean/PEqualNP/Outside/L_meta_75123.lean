import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_75123 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33013031 (5 * i.val + j.val)) C) := by
  refine ⟨{ gates := [⟨.or, [5, 6]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [0, 11]⟩, ⟨.and, [1, 12]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [18, 17]⟩, ⟨.or, [19, 4]⟩, ⟨.or, [20, 5]⟩], output := 21 }, ?_, by decide +kernel, by decide, by decide +kernel⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

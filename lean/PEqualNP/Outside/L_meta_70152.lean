import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_70152 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11765793 (5 * i.val + j.val)) C) := by
  refine ⟨{ gates := [⟨.or, [5, 6]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [11, 5]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [3, 12]⟩, ⟨.and, [4, 13]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [18, 16]⟩, ⟨.or, [19, 17]⟩], output := 20 }, ?_, by decide +kernel, by decide, by decide +kernel⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

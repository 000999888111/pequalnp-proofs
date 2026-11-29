import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_74857 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 28106219 (5 * i.val + j.val)) C) := by
  refine ⟨{ gates := [⟨.or, [5, 6]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [7, 11]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [14, 10]⟩, ⟨.or, [5, 12]⟩, ⟨.or, [6, 12]⟩, ⟨.and, [0, 11]⟩, ⟨.and, [1, 13]⟩, ⟨.and, [2, 15]⟩, ⟨.and, [3, 16]⟩, ⟨.and, [4, 17]⟩, ⟨.or, [18, 19]⟩, ⟨.or, [23, 20]⟩, ⟨.or, [24, 21]⟩, ⟨.or, [25, 22]⟩], output := 26 }, ?_, by decide +kernel, by decide, by decide +kernel⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

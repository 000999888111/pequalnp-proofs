import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_70404 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15998017 (5 * i.val + j.val)) C) := by
  refine ⟨{ gates := [⟨.or, [2, 4]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [1, 10]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [11, 5]⟩, ⟨.and, [12, 6]⟩, ⟨.and, [10, 7]⟩, ⟨.and, [13, 8]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [18, 16]⟩, ⟨.or, [19, 17]⟩], output := 20 }, ?_, by decide +kernel, by decide, by decide +kernel⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

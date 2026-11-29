import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_67214 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 67965692725 (6 * i.val + j.val)) C) := by
  refine ⟨{ gates := [⟨.or, [6, 10]⟩, ⟨.or, [8, 11]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [9, 13]⟩, ⟨.or, [7, 11]⟩, ⟨.or, [7, 12]⟩, ⟨.and, [0, 14]⟩, ⟨.and, [1, 15]⟩, ⟨.and, [2, 16]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [4, 17]⟩, ⟨.or, [18, 19]⟩, ⟨.or, [23, 20]⟩, ⟨.or, [24, 21]⟩, ⟨.or, [25, 22]⟩, ⟨.or, [26, 5]⟩], output := 27 }, ?_, by decide +kernel, by decide, by decide +kernel⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

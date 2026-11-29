import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_70298 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12988775 (5 * i.val + j.val)) C) := by
  refine ⟨{ gates := [⟨.or, [7, 0]⟩, ⟨.or, [8, 1]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 11]⟩, ⟨.not, [13]⟩, ⟨.and, [14, 12]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [13, 0]⟩, ⟨.and, [15, 16]⟩], output := 18 }, ?_, by decide +kernel, by decide, by decide +kernel⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

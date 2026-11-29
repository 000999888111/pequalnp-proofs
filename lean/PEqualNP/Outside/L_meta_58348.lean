import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58348 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (279071667 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.or, [2, 3]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [3, 2]⟩, ⟨.or, [10, 8]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [4, 11]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [9, 0]⟩, ⟨.and, [14, 13]⟩, ⟨.not, [16]⟩, ⟨.and, [15, 17]⟩], 18⟩, ?_, by decide, by decide⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

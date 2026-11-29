import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58785 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (277007289 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.or, [5, 3]⟩, ⟨.or, [4, 0]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [2, 1]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [9, 8]⟩, ⟨.or, [1, 2]⟩, ⟨.not, [7]⟩, ⟨.not, [11]⟩, ⟨.and, [5, 3]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [8, 13]⟩, ⟨.and, [10, 16]⟩, ⟨.or, [15, 18]⟩], 19⟩, ?_, by decide, by decide⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

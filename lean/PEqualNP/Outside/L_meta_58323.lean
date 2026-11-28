import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58323 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274894005 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.or, [3, 5]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [8, 3]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [12, 11]⟩, ⟨.not, [10]⟩, ⟨.and, [9, 12]⟩, ⟨.not, [15]⟩, ⟨.or, [14, 13]⟩, ⟨.and, [16, 17]⟩], 18⟩, ?_, by decide, by decide⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

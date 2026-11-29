import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58371 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (815943613 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.or, [3, 0]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [4, 2]⟩, ⟨.or, [4, 8]⟩, ⟨.not, [10]⟩, ⟨.and, [1, 0]⟩, ⟨.and, [9, 3]⟩, ⟨.and, [4, 2]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [15, 14]⟩, ⟨.or, [16, 11]⟩, ⟨.not, [17]⟩], 18⟩, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel

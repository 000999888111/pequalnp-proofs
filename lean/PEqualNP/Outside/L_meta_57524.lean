import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57524 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6408635 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.or, [2, 3]⟩, ⟨.or, [4, 3]⟩, ⟨.or, [5, 1]⟩, ⟨.or, [0, 8]⟩, ⟨.not, [2]⟩, ⟨.not, [7]⟩, ⟨.not, [9]⟩, ⟨.and, [11, 1]⟩, ⟨.and, [12, 6]⟩, ⟨.and, [10, 0]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [16, 15]⟩], 17⟩, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel

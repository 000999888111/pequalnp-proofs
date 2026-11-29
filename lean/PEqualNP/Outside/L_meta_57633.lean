import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57633 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270584887 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.and, [1, 5]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [0, 4]⟩, ⟨.not, [9]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [10, 13]⟩, ⟨.and, [12, 14]⟩, ⟨.not, [15]⟩, ⟨.or, [6, 16]⟩], 17⟩, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel

import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58906 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2182588 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.or, [0, 1]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [5, 3]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [5, 9]⟩, ⟨.not, [11]⟩, ⟨.not, [13]⟩, ⟨.and, [12, 6]⟩, ⟨.and, [15, 3]⟩, ⟨.and, [14, 7]⟩, ⟨.or, [16, 17]⟩, ⟨.or, [19, 18]⟩], 20⟩, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel

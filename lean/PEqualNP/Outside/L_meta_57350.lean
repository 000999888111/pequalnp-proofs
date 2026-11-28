import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57350 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2197421 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.or, [2, 1]⟩, ⟨.or, [3, 1]⟩, ⟨.or, [4, 1]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [0, 9]⟩, ⟨.not, [8]⟩, ⟨.not, [10]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [11, 0]⟩, ⟨.and, [12, 7]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [16, 15]⟩], 17⟩, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel

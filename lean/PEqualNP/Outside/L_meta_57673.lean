import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57673 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270699703 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.or, [1, 2]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [0, 9]⟩, ⟨.not, [10]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [1, 12]⟩, ⟨.and, [3, 13]⟩, ⟨.and, [7, 11]⟩, ⟨.or, [14, 15]⟩, ⟨.not, [16]⟩], 17⟩, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel

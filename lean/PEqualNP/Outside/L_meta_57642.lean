import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57642 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270649770 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.or, [1, 5]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [3, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [3, 9]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [6, 10]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [12, 13]⟩, ⟨.not, [14]⟩, ⟨.and, [11, 15]⟩], 16⟩, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel

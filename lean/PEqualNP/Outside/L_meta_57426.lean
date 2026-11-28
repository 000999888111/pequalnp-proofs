import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57426 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4295085 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.or, [4, 0]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [3, 6]⟩, ⟨.not, [7]⟩, ⟨.not, [8]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [8, 2]⟩, ⟨.and, [10, 1]⟩, ⟨.and, [9, 6]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [15, 13]⟩, ⟨.or, [16, 14]⟩], 17⟩, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel

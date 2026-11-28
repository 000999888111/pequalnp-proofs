import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57619 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270584117 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.or, [0, 1]⟩, ⟨.or, [3, 1]⟩, ⟨.or, [5, 2]⟩, ⟨.or, [5, 4]⟩, ⟨.not, [6]⟩, ⟨.not, [8]⟩, ⟨.or, [11, 10]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [9, 6]⟩, ⟨.and, [12, 13]⟩, ⟨.and, [15, 14]⟩, ⟨.not, [16]⟩], 17⟩, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel

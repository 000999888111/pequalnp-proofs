import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57785 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (17072 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.or, [3, 1]⟩, ⟨.or, [5, 4]⟩, ⟨.not, [0]⟩, ⟨.not, [2]⟩, ⟨.not, [6]⟩, ⟨.not, [7]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [11, 0]⟩, ⟨.or, [10, 1]⟩, ⟨.and, [12, 13]⟩, ⟨.and, [16, 14]⟩, ⟨.and, [17, 15]⟩], 18⟩, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel

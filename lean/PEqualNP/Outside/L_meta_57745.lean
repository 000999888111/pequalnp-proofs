import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57745 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (279104949 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.or, [0, 1]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [5, 9]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [12, 15]⟩, ⟨.not, [16]⟩], 17⟩, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel

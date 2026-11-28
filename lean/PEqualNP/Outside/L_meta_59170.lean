import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_59170 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270584106 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.or, [0, 2]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [1, 11]⟩, ⟨.not, [6]⟩, ⟨.not, [9]⟩, ⟨.not, [12]⟩, ⟨.and, [9, 0]⟩, ⟨.and, [7, 1]⟩, ⟨.and, [14, 13]⟩, ⟨.or, [16, 17]⟩, ⟨.or, [19, 15]⟩, ⟨.or, [20, 18]⟩], 21⟩, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel

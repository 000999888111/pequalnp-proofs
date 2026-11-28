import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57383 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2199225 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [1, 0]⟩, ⟨.or, [4, 2]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [1, 0]⟩, ⟨.or, [9, 8]⟩, ⟨.not, [10]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [4, 3]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [16, 11]⟩], 17⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

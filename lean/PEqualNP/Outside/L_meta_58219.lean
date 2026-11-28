import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58219 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270551343 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [3, 1]⟩, ⟨.or, [2, 0]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [10, 5]⟩, ⟨.or, [1, 0]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [13, 1]⟩, ⟨.not, [15]⟩, ⟨.or, [14, 16]⟩], 17⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

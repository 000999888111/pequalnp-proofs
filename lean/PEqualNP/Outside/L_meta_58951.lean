import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58951 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6375585 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.and, [1, 0]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [8, 1]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [9, 0]⟩, ⟨.and, [11, 10]⟩, ⟨.or, [12, 5]⟩, ⟨.or, [13, 4]⟩, ⟨.not, [14]⟩, ⟨.and, [5, 11]⟩, ⟨.and, [4, 10]⟩, ⟨.or, [17, 15]⟩, ⟨.or, [18, 16]⟩], 19⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

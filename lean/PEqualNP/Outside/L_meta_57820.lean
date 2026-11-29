import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57820 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2114716 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [1, 4]⟩, ⟨.or, [2, 0]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [3, 1]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [9, 2]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [10, 5]⟩, ⟨.or, [13, 12]⟩, ⟨.and, [14, 11]⟩, ⟨.or, [12, 11]⟩, ⟨.not, [15]⟩, ⟨.and, [17, 16]⟩], 18⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

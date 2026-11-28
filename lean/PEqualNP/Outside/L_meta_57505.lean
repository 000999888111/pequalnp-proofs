import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57505 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6375613 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [3, 2]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [10, 3]⟩, ⟨.or, [9, 1]⟩, ⟨.or, [12, 11]⟩, ⟨.and, [13, 8]⟩, ⟨.or, [7, 13]⟩, ⟨.not, [14]⟩, ⟨.and, [15, 16]⟩], 17⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

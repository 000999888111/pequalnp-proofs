import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58104 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4377274 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.and, [1, 2]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [5, 4]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [1, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 0]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [9, 1]⟩, ⟨.or, [2, 14]⟩, ⟨.or, [13, 3]⟩, ⟨.and, [16, 15]⟩], 17⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57502 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6375591 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [1, 0]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [2, 0]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [9, 4]⟩, ⟨.and, [7, 11]⟩, ⟨.or, [12, 10]⟩, ⟨.not, [13]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [16, 8]⟩], 17⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

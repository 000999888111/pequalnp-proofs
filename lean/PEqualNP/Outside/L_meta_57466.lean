import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57466 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4344495 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.and, [2, 1]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [4, 3]⟩, ⟨.or, [4, 9]⟩, ⟨.not, [12]⟩, ⟨.and, [13, 10]⟩, ⟨.or, [11, 14]⟩], 15⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

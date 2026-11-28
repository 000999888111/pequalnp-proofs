import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57381 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2198973 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [3, 0]⟩, ⟨.and, [4, 2]⟩, ⟨.or, [5, 4]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [9, 1]⟩, ⟨.and, [10, 6]⟩, ⟨.or, [7, 6]⟩, ⟨.not, [11]⟩, ⟨.or, [12, 1]⟩, ⟨.and, [14, 13]⟩], 15⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57348 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2197310 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [5, 4]⟩, ⟨.or, [4, 3]⟩, ⟨.or, [6, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [9, 1]⟩, ⟨.and, [8, 0]⟩, ⟨.or, [10, 2]⟩, ⟨.or, [2, 0]⟩, ⟨.and, [13, 1]⟩, ⟨.and, [12, 7]⟩, ⟨.or, [15, 11]⟩, ⟨.or, [16, 14]⟩], 17⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

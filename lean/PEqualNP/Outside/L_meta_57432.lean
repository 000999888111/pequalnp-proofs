import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57432 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4310695 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.and, [4, 3]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [4, 3]⟩, ⟨.and, [7, 2]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 5]⟩, ⟨.or, [2, 7]⟩, ⟨.not, [11]⟩, ⟨.and, [12, 13]⟩, ⟨.and, [10, 0]⟩, ⟨.or, [14, 15]⟩], 16⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

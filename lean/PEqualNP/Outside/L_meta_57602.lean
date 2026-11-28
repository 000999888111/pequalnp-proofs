import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57602 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270551215 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [4, 1]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [9, 2]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [5, 11]⟩, ⟨.and, [10, 6]⟩, ⟨.or, [13, 12]⟩, ⟨.and, [5, 7]⟩, ⟨.not, [14]⟩, ⟨.or, [15, 16]⟩], 17⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

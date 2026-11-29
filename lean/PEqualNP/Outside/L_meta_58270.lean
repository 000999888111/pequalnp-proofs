import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58270 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270666159 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [1, 2]⟩, ⟨.and, [5, 2]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [10, 7]⟩, ⟨.or, [4, 12]⟩, ⟨.and, [12, 4]⟩, ⟨.or, [14, 9]⟩, ⟨.and, [15, 11]⟩, ⟨.not, [16]⟩, ⟨.and, [17, 13]⟩], 18⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

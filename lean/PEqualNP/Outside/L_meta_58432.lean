import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58432 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2149558 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [5, 1]⟩, ⟨.or, [6, 4]⟩, ⟨.not, [0]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [9, 2]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [11, 7]⟩, ⟨.or, [12, 1]⟩, ⟨.and, [14, 10]⟩, ⟨.not, [13]⟩, ⟨.or, [16, 0]⟩, ⟨.or, [15, 11]⟩, ⟨.and, [17, 18]⟩], 19⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

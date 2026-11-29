import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58474 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2180650 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [3, 0]⟩, ⟨.or, [4, 2]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [9, 7]⟩, ⟨.or, [10, 5]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [5, 11]⟩, ⟨.not, [11]⟩, ⟨.and, [8, 1]⟩, ⟨.and, [14, 12]⟩, ⟨.or, [15, 16]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [17, 18]⟩], 19⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

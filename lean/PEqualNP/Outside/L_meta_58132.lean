import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58132 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6376380 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.and, [3, 2]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [0, 4]⟩, ⟨.not, [7]⟩, ⟨.not, [8]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [11, 0]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [14, 7]⟩, ⟨.or, [15, 10]⟩, ⟨.or, [16, 13]⟩, ⟨.and, [12, 17]⟩], 18⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

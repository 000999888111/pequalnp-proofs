import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58244 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270584240 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [2, 3]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [9, 1]⟩, ⟨.or, [11, 0]⟩, ⟨.or, [10, 5]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [12, 13]⟩, ⟨.not, [15]⟩, ⟨.or, [16, 14]⟩], 17⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

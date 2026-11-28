import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58775 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274910650 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.and, [4, 2]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [1, 5]⟩, ⟨.not, [3]⟩, ⟨.or, [9, 3]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [11, 12]⟩, ⟨.and, [10, 1]⟩, ⟨.or, [14, 8]⟩, ⟨.or, [9, 7]⟩, ⟨.or, [15, 13]⟩, ⟨.not, [16]⟩, ⟨.or, [17, 18]⟩], 19⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

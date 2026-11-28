import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58564 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2297143 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [4, 5]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [0, 13]⟩, ⟨.or, [9, 14]⟩, ⟨.or, [0, 12]⟩, ⟨.and, [3, 16]⟩, ⟨.not, [17]⟩, ⟨.and, [15, 18]⟩], 19⟩, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel

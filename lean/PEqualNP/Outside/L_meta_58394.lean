import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58394 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2114724 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [3, 1]⟩, ⟨.not, [1]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [3, 1]⟩, ⟨.or, [8, 10]⟩, ⟨.not, [0]⟩, ⟨.or, [11, 9]⟩, ⟨.or, [12, 5]⟩, ⟨.and, [12, 5]⟩, ⟨.or, [15, 13]⟩, ⟨.or, [14, 2]⟩, ⟨.not, [16]⟩, ⟨.and, [18, 17]⟩], 19⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

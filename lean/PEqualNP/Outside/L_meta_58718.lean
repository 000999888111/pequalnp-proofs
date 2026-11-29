import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58718 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270682273 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [2, 1]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [4, 3]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [4, 10]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [13, 12]⟩, ⟨.or, [11, 5]⟩, ⟨.and, [16, 15]⟩, ⟨.not, [17]⟩, ⟨.and, [18, 14]⟩], 19⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

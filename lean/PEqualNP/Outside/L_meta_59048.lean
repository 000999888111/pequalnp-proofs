import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_59048 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270700349 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [2, 1]⟩, ⟨.or, [5, 3]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [7, 10]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [1, 0]⟩, ⟨.or, [6, 11]⟩, ⟨.not, [14]⟩, ⟨.and, [13, 12]⟩, ⟨.or, [16, 15]⟩, ⟨.or, [17, 8]⟩], 18⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
